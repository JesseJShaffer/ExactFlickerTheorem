# Stage 6 Specsheet — `LimitsAndBounds/` (`17` Modules: `#065`–`#081`)

- **Folder:** [LimitsAndBounds/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds) (`10` root, `3` in `Shield_AntiShield/`, `4` in `PrimeGaps/`)
- **Authoritative Sources:**
  - [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) (pp. 5–8, 12–15, 19: `GPF_max(τ, X)` & `N_min(τ)` master table, Quotient-Zone $m_{\mathrm{one}}$ vs. $m_{\mathrm{shell}}$, zero-overlap species sums)
  - `5UP — Exact Species (ES), Track F, PrimeEX Expansion, and GPF Applications` (`2026-10-11`, §§1–8) & Drive `TrackF_ES_MinimumProductBounds.lean` (`lpf_power_depth_le_carrier`, `gpf_two_floor_le_carrier`, `gpf_odd_floor_le_carrier`, `gpf_odd_full_power_floor_le_carrier`, species radius clipping)
  - `LPF, GPF, Rails, and Shells in 5UP / 5iBER Space` (`2026-10-12`, §§1–7: `LPF` vs. `GPD = N/LPF` vs. `GPF_prime`, dual rail envelope $a^k \le N \le b^k$, fixed-GPF capacities $A(n,k), S(n,k), R(n,k), C(n,\lambda)$, cube-cutoff 3-shell PP/PS/SS)
  - `CatalanRefocus` (`2026-10-19` Step 01, Compatibility Note 03/05, Living Registry `CR-OWN-001`–`002`, `CR-HOR-001`–`007`, `CR-COM-001`–`007`, `CR-PHY-001`–`006`, & `2026-10-24` v2 `ExactSignature` Reversal + `ExactGapSignature` Processions)
  - `S02 — LPF/GPF Rails, Cofactor Ownership, Square Frontiers, Quotient Reciprocity, and Track F/Track A Dependencies` (`2026-10-23`: `S02.1`–`S02.25`, 4 cofactor regimes `PP/PC/CP/CC`, `p^2 + q^2 ≤ 2M` CC square budget, `pairProperOwner`, ESR4 proper-support union/excess, U1 `CP` vs. ESR5 `PC` orientation bridge, and `targetShield_prime_complement_below_square`)
  - `The Shield in 5UP–MUR Goldbach Theory`, `Complete Conditions for Goldbach Pair Preservation`, `Protective Shield and Complete Shield Certificate`, `5UP/MUR — Anti-Shield Mathematical Review`, & `Perfect Anti-Shield Coverage` (`2026-10-28` syntheses; [TrackBC_V58AntiShieldCoverage.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackBC/Capacity_and_Transfer/TrackBC_V58AntiShieldCoverage.lean), [TrackBC_V68ACompensatedShield.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackBC/Capacity_and_Transfer/TrackBC_V68ACompensatedShield.lean), `Step40`, `Step66`–`Step69`): Protective vs. Complete vs. Capacity Shield, First-Missing-Prime $r(2M)$ & Remaining-Owner $\mathcal{Q}(E,x)$, 12 Quotient-One Modulo Rules (`R01`–`R12`) & Active Alphabet $T_E$, Local/Primorial/Factorial-Bracket/Diameter/Triangle Anti-Shield, V58 Perfect Anti-Shield Coverage, V59 Redundancy Excess, V68 Compensated Shield $G + B = S + J + X$, 6-Method Anti-Shield Refutation Portfolio, & 10-Route Shield Portfolio
  - [ResearchConvoBisections.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ResearchConvoBisections.pdf) (`Step253a`–`Step253c`) & [Step243](file:///home/nothideokuze/NewMagik/ES_Zeros/Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean)
- **Stage Role:** Establishes exact composite height/valuation ceilings, Exact & Pseudo **`LPF`** (physical/calculation first-owner & forward infinite rail) vs. **`GPF`** (combinatorial stage-root owner & finite-alphabet downward shell) limits across **six distinct application domains**, universal & local modular exclusions (`powerFreeMURLaneSet`), exact species & fixed-GPF shell densities, bounded $P_n \to P_{n+1}$ prime/primorial clamps, the **`Shield_AntiShield/`** suite, and the **`PrimeGaps/`** injectivity & Fibonacci/Lucas growth suite.
- **Quarantine Summary:** `17 / 17` Main Discrete Backbone (`quarantined_rc: false`; **`0` `ℝ`/`ℂ` imports**).

---

## Master Multi-Application LPF & GPF Limits Matrix

To prevent conflating calculation traversal, combinatorial root ownership, cofactor types (`GPD = n / LPF(n)` vs. `m_one = n / GPF(n)` vs. `m_shell = n / GPF(n)^{v_{gpf}}`), or carrier domains, the specsheet separates **six application regimes**:

| Application Domain | LPF Limit / Identity (Physical First-Owner Axis) | GPF Limit / Identity (Combinatorial Stage-Root Axis) | Canonical Module(s) |
|---|---|---|---|
| **1. Universal Integer Symmetry & Cofactor Reduction** | $\mathrm{LPF}(ab) = \min(\mathrm{LPF}(a), \mathrm{LPF}(b))$; $z = n/\mathrm{LPF}(n)$ (`GPD`) obeys $z = 1 \lor (z \ge p \land \mathrm{LPF}(z) \ge p)$; iterating $T(n) = n/\mathrm{LPF}(n)$ takes $\Omega(n)-1$ steps to $\mathrm{GPF}(n)$. | $\mathrm{GPF}(ab) = \max(\mathrm{GPF}(a), \mathrm{GPF}(b))$; $\mathrm{GPFSignature}(n) = \mathrm{reverse}(\mathrm{LPFSignature}(n))$; disjoint joint shells $\mathbb{N}_{\ge 2} = \bigsqcup_{r \le g} \mathcal{J}_{r,g}$ ($r = g \iff \omega = 1$). | `#066`, `#068`, `#069` |
| **2. Multiplicative Depth ($\Omega$), Valuation ($v_p$) & Height ($H$) Limits** | $q^{\Omega(n)} \le n$ (`lpf_power_depth_le_carrier`); fixed-LPF $P_i$ squarefree $k$-factor floor $n \ge \prod_{j=0}^{k-1} P_{i+j}$; composite activation $p^2 \le n \iff p \le \lfloor\sqrt{n}\rfloor$. | Dual envelope $q^{\Omega(n)} \le n \le g^{\Omega(n)}$; Track F root-power floor $g^{v_g} b^{\Omega - v_g} \le n$, general $g \cdot 2^{\Omega-1} \le n$, odd $g \cdot 3^{\Omega-1} \le n$ & $g^{v_g} \cdot 3^{\Omega - v_g} \le n$; height caps $p^{v_p(n)} \le H$, $2^{\Omega(n)} \le H$ (odd $3^{\Omega(n)} \le H$). | `#065`, `#066`, `#068` |
| **3. Fixed-Stage Horizons & Carrier-Specific Species Bounds** | LPF rail count $\#(\mathcal{L}_p \cap [2,H]) = \mathbf{1}_{p \le H} + \sum_{m=p}^{\lfloor H/p\rfloor} \mathbf{1}_{\gcd(m, P_{<p})=1}$; rough stage floor $q_{\mathrm{next}} \le \mathrm{LPF}(n)$. | Semiprime horizon $\max \mathcal{PP}(p_n) = p_n^2$ ($p^2 < pg < g^2$, turnover $p_n p_{n+1} > p_n^2$); higher fixed-pattern ceiling $\prod q_j^{e_j} \le \prod p_{n-j+1}^{e_j} \le p_n^{\sum e_j}$ (`CR-HOR-004`); fixed-GPF general vs. odd species floors (`2g/3g`, `6g/15g`, two `(2,1)` orientations `q^2g` vs. `qg^2`) & upper $\mathrm{GPF}_{\max}(\tau, q_0, q_1, q_2, X)$ across Full `(2,3,5)`, Odd/MUR `(3,5,7)`, and $q_E$-Shielded `(q_E, q_{E,2}, q_{E,3})`; above-$\sqrt{E}$ 8-species `k=0` extinction. | `#066`, `#068`, `#072` |
| **4. CatalanRefocus History Multiplicity & Alternate-History Onsets** | LPF-first telescoping surplus $\prod_{i=1}^k h_i - 1 = \sum_{i=1}^k (h_i - 1)\prod_{j<i} h_j$; LPF-source 4th-power onset $N_{\min}(r, g) = r^4 g$ ($r^4$ on diagonal $r=g$). | Reversal invariance $m(\mathrm{LPFSignature}) = m(\mathrm{GPFSignature}) = \prod_{p\mid n}\mathrm{part}(b(v_p))$; local onset $h_p(e) > 1 \iff e \in \{4\} \cup \{6,7,\dots\}$; source-located thresholds $r^4 g < \min(r p^4 g, r g^4)$ with $r p^4 g < r g^4 \iff p^4 < g^3$ (`CR-HOR-005`–`006`, `CHG-S6-01`). | `#069`, `#072` |
| **5. `ExactGapSignature` Processions & Anchored Factorial Waves** | Anchored `New_r(B, L)` ($B = m!, r = P_{\mathrm{next}}(m)$) exact LPF-$r$ sieve; power-offset ray $s_{e+1} = s_e + t_e r^e$ with termination $s_e > L \implies 0$; 4th-power cofactor band $\lfloor B/p^4\rfloor + 1 \le a \le \lfloor(B+L)/p^4\rfloor$. | Fixed-base varying-prime open gap $G(B q_1^e, B q_2^e) = B(q_2^e - q_1^e) - 1$ (`G(pq_1, pq_2) = p(q_2 - q_1) - 1`); pure power step $p^{e+1}-p^e = p^e(p-1)$; 4 distance origins (`pq`, `pq-1`, `p(q-1)`, `p(q-1)-1`). | `#066`, `#068` |
| **6. Bilateral MUR / Track A / Track F Paired-Endpoint & Shield Limits** | Joint `(p,q,z,w)` partition $pz + qw = 2M$ into 4 regimes `PP/PC/CP/CC`; **CC square budget** $p^2 + q^2 \le 2M$ ($2M < p^2+q^2 \implies \mathrm{Prime}(L)\lor\mathrm{Prime}(U)$); `pairProperOwner = min` proper LPF; ESR4 union excess; U1 `CP` nonresonance ($p \nmid 2M, g \leftrightarrow (2M-g)/p$) vs. ESR5 `PC` orientation (`TF-S02-ORIENT-01`); Target Shield $E - p < (P+1)^2 \implies \mathrm{Prime}(E-p)$. | Species radius clipping $\max(0, B_{\min}-M) \le R \le M - A_{\min}$ (empty if $A_{\min}+B_{\min} > 2M$); ESR3 disjoint `lowerGpfFiber` (`g_lowerGPF` kept distinct from `g_upperPrimeSource`); Quotient-Band reciprocity $C(n,q) = (m,r)$ for $m \le \lfloor\sqrt{n}\rfloor$ & reflected borrow $C(E-L, d)$. | `#065`, `#066`, `#067`, `#068`, `#075` |

---

## `#065` — `LimitsAndBounds.CompositeKnowledgeRules`
- **Live Module:** [CompositeKnowledgeRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/CompositeKnowledgeRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of `Step243.not_prime_mul_of_primes` + `elim_mul` (`Step253a`) + **Height/Valuation/Multiplicity Ceilings** (`2026-10-11` §5.3 & `TrackF_ES_MinimumProductBounds.uniform_floor_pow_le_carrier`) + **Quotient-Band Reciprocity (`S02.13`) & Reflected QR Signature Borrow (`S02.14`)** (`2026-10-23` `FullModularQuotientBands` & `UnitModularSignatureComplementBridge`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
  public import PrimePulseGenerator.PrimeKnowledgeRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.CompositeKnowledgeRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Proper composite predicate `2 ≤ n ∧ ¬ Nat.Prime n` (equivalently `4 ≤ n ∧ ∃ d u, 2 ≤ d ∧ d ≤ u ∧ d * u = n`). -/
  def IsProperComposite (n : ℕ) : Prop :=
    2 ≤ n ∧ ¬ (n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)

  /-- Constructive integer floor base-`b` logarithm `⌊log_b H⌋` (`0` for `b < 2 ∨ H = 0`), reusing `eMaxExec H b`. -/
  def ilogBaseExec (b H : ℕ) : ℕ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec H b

  /-- Exact quotient band `B_q(n) = {m ∈ [1, n] | n / (q + 1) < m ∧ m ≤ n / q}` (`FullModularQuotientBands`, `S02` §5.1). -/
  def quotientBandFinset (n q : ℕ) : Finset ℕ :=
    (Finset.Icc 1 n).filter (fun m => n / (q + 1) < m ∧ m ≤ n / q)

  /-- Reflected QR signature `(Q_U, r_U)` of `E - L` modulo `d` with explicit borrow (`S02.14`). -/
  def reflectedQRWithBorrow (d Q s A r : ℕ) : ℕ × ℕ :=
    if r ≤ s then (Q - A, s - r) else (Q - A - 1, s + d - r)

  /-- Height-scoped projection of `#064`'s `FTDMLocalWindowSet`, retaining `(waveQuot, waveSlot)` quotients and RSC samples (`PREF-1/2/4`). -/
  def scopeWindowByHeight {A lo hi : ℕ}
      (L : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMLocalWindowSet A lo hi) (H : ℕ) :
      Finset (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A) :=
    (L.carrier.filter (· ≤ H)).image L.sampleAt

  /-- Composable height-scoped `ScopedFTDMCarrier` filter (`v1.5.5` FTDM Carrier Continuity Lock, zero `decide`). -/
  def scopeCarrierByHeight {A : ℕ}
      (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A) (H : ℕ) :
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A :=
    S.filterBy (fun s => Nat.ble s.n H)
  ```
- **Exported Theorems:**
  ```lean
  theorem not_prime_of_proper_product (a b : ℕ) {n : ℕ}
      (h_eq : (a + 2) * (b + 2) = n) : IsProperComposite n
  theorem isProperComposite_iff_balanced_factor_pair {n : ℕ} :
      IsProperComposite n ↔ ∃ d u : ℕ, 2 ≤ d ∧ d ≤ u ∧ d * u = n
  theorem composite_four_le {n : ℕ} (hc : IsProperComposite n) : 4 ≤ n
  /-- **Height, Valuation & Multiplicative-Depth Ceilings (`2026-10-11` §5.3 & `uniform_floor_pow_le_carrier`):**
      For `2 ≤ n ≤ H`:
      1. Uniform prime-support floor: `(∀ p ∈ primeSupportFinset n, b ≤ p) → b ^ bigOmega n ≤ n`,
      2. General depth ceiling: `2 ^ bigOmega n ≤ H` (`bigOmega n ≤ ilogBaseExec 2 H`),
      3. Odd depth ceiling (`n % 2 = 1`): `3 ^ bigOmega n ≤ H` (`bigOmega n ≤ ilogBaseExec 3 H`),
      4. Individual prime valuation ceiling (`2 ≤ p`): `p ^ eDepthExec n p ≤ H` (`eDepthExec n p ≤ ilogBaseExec p H`). -/
  theorem valuation_pow_le_and_bigOmega_height_ceilings {n H b p : ℕ}
      (hn2 : 2 ≤ n) (hnH : n ≤ H) (hp2 : 2 ≤ p) :
      let Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
      ((∀ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, b ≤ q) → b ^ Ω ≤ n) ∧
      2 ^ Ω ≤ H ∧ Ω ≤ ilogBaseExec 2 H ∧
      (n % 2 = 1 → 3 ^ Ω ≤ H ∧ Ω ≤ ilogBaseExec 3 H) ∧
      p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ H ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ≤ ilogBaseExec p H
  /-- **`v1.5.5` Carrier Continuity: Valuation & Multiplicative-Depth Bounds Directly on `scopeCarrierByHeight S H`:** -/
  theorem scopeCarrierByHeight_valuation_and_depth_bounds {A H : ℕ}
      (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A) :
      let S_H := scopeCarrierByHeight S H
      ∀ n ∈ S_H.carrier,
        let s := S_H.sampleAt n
        s.n ≤ H ∧
        s.lpfDivisor ^ s.bigOmega ≤ s.n ∧
        2 ^ s.bigOmega ≤ H ∧
        (s.n % 2 = 1 → 3 ^ s.bigOmega ≤ H)
  /-- **`S02.13` Quotient-Band Membership, Cardinality & `≤ √n` Reciprocity (`FullModularQuotientBands`):**
      1. For `1 ≤ q, m ≤ n`, `n / m = q ↔ m ∈ quotientBandFinset n q`, with `(quotientBandFinset n q).card = n / q - n / (q + 1)`,
      2. For `2 ≤ m ≤ isqrtExec n`, setting `q = n / m` and `r = n % m` gives `m ≤ q`, `r < m`, and exact reciprocal QR state `(n / q, n % q) = (m, r)`! -/
  theorem quotientBand_card_and_sqrt_reciprocity {n m q : ℕ} (hn2 : 2 ≤ n) :
      (1 ≤ q → 1 ≤ m → m ≤ n → (n / m = q ↔ m ∈ quotientBandFinset n q)) ∧
      (1 ≤ q → (quotientBandFinset n q).card = n / q - n / (q + 1)) ∧
      (2 ≤ m → m ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
        n / (n / m) = m ∧ n % (n / m) = n % m)
  /-- **`S02.14` Exact Reflected QR Signature Borrow Identity (`UnitModularSignatureComplementBridge`):** -/
  theorem signature_complement_qr_with_borrow {E L d : ℕ}
      (hd : 0 < d) (hLE : L ≤ E) :
      (E - L) / d = (reflectedQRWithBorrow d (E / d) (E % d) (L / d) (L % d)).1 ∧
      (E - L) % d = (reflectedQRWithBorrow d (E / d) (E % d) (L / d) (L % d)).2
  ```

---

## `#066` — `LimitsAndBounds.LPFownershipRules`
- **Live Module:** [LPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/LPFownershipRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [JointOwnerPartition.lean](file:///home/nothideokuze/NewMagik/FiberSpace/Core/First_Ownership/JointOwnerPartition.lean) + `S02` (`2026-10-23`: `S02.1`–`S02.12` sharp cofactor gap `z = 1 ∨ z ≥ p`, `InverseProcession` cofactor roughness `LPF(z) ≥ p`, 4 joint regimes `PP/PC/CP/CC`, CC owner-square budget `p^2 + q^2 ≤ 2M`, symmetric pair gcd, and `pairProperOwner`) + `CatalanRefocus` (`CR-OWN-001`, `CR-HOR-003`, `CR-PHY-001`–`006` anchored factorial first-owner sieve & power-ray termination) + `2026-10-12` Rails/Shells §§1–3 (`GPD = n / LPF(n)` iterated reduction to `GPF(n)` & fixed-LPF squarefree floor) + `Step253a` (`0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.CompositeKnowledgeRules
  public import ExactSpecies.PvenDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules

  @[expose] public section
  ```
- **Exported Definitions & Types (Multi-Application LPF Limits & Paired First-Owner Regimes):**
  ```lean
  /-- Canonical least prime factor `lpfOf n := n.minFac` (`≥ 2` for `n ≥ 2`). -/
  def lpfOf (n : ℕ) : ℕ := n.minFac

  /-- **Greatest Proper Divisor / Canonical LPF Cofactor `GPD(n) = lpfCofactor n := n / n.minFac` (`2026-10-12` §2.2):**
      Immediate reduction parent `T(n)` (kept strictly distinct from `gpfOf n`: e.g. `105 ↦ GPD = 35 ≠ GPF = 7`). -/
  def lpfCofactor (n : ℕ) : ℕ := n / n.minFac

  /-- Iterated LPF peel `iterLPFCofactor k n = T^[k](n)` removing one least prime factor per step (`2026-10-12` §2.3). -/
  def iterLPFCofactor : ℕ → ℕ → ℕ
    | 0, n => n
    | k + 1, n => iterLPFCofactor k (lpfCofactor n)

  /-- Canonical ascending `LPFSignature(n) = [(p_1, e_1), ..., (p_k, e_k)]` (`p_1 < ... < p_k`, `2026-10-24` §1). -/
  def lpfSignature (n : ℕ) : List (ℕ × ℕ) :=
    ((ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).sort (· ≤ ·)).map
      (fun p => (p, Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))

  /-- **Four Exhaustive Joint-Owner Cofactor Regimes on Physical Pairs `(L, U) = (M - R, M + R)` (`S02.3`–`S02.4`):** -/
  inductive JointCofactorRegime where
    | PP | PC | CP | CC
    deriving DecidableEq, Repr

  def classifyJointCofactorRegime (M R : ℕ) : JointCofactorRegime :=
    let L := M - R
    let U := M + R
    let z := lpfCofactor L
    let w := lpfCofactor U
    if z == 1 then (if w == 1 then .PP else .PC)
    else (if w == 1 then .CP else .CC)

  /-- Physical odd-endpoint MUR radius carrier `R_M = {R ≤ M - 3 | (M - R) % 2 = 1}` of exact cardinality `⌊(M - 1) / 2⌋` (`S02` §2). -/
  def midpointOddRadiusFinset (M : ℕ) : Finset ℕ :=
    (Finset.range (M - 2)).filter (fun R => (M - R) % 2 = 1)

  /-- **First Proper Pair-Obstruction Owner `pairProperOwner M R` (`S02.8`, `MISC-S02-002`):**
      Minimum LPF across **composite** endpoints of `(M - R, M + R)`, returning `0` on `PP` prime–prime pairs (prime-self stages excluded!). -/
  noncomputable def pairProperOwner (M R : ℕ) : ℕ :=
    let L := M - R
    let U := M + R
    if CompositeKnowledgeRules.IsProperComposite L then
      if CompositeKnowledgeRules.IsProperComposite U then
        Topologies.Domains.NaturalNumbers.natMin (lpfOf L) (lpfOf U)
      else lpfOf L
    else if CompositeKnowledgeRules.IsProperComposite U then lpfOf U
    else 0

  /-- **`CR-PHY-002` Anchored New-LPF-Owner Sieve `New_r(B, W_m, L)` (`CatalanRefocus` Step 01 §5):**
      `{B + s | 1 ≤ s ≤ L ∧ r ∣ (B + s) ∧ Coprime s W_m ∧ r * r ≤ B + s}`. -/
  def anchoredNewOwnerFinset (B W_m r L : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 L).filter (fun s => r ∣ (B + s) ∧ Nat.Coprime s W_m ∧ r * r ≤ B + s)).image (B + ·)
  ```
- **Exported Theorems:**
  ```lean
  theorem lpfOf_mul_lpfCofactor (n : ℕ) : lpfOf n * lpfCofactor n = n
  /-- **`CR-OWN-001` Multiplicative LPF Transfer, Power-Depth Floor & Iterated Reduction to Terminal Prime (`2026-10-12` §§1.3, 2.3):**
      1. `lpfOf (a * b) = natMin (lpfOf a) (lpfOf b)` for `a, b ≥ 2`,
      2. `lpfOf n ^ bigOmega n ≤ n` (`lpf_power_depth_le_carrier`),
      3. Iterating `lpfCofactor` for `bigOmega n - 1` steps reaches a prime dividing `n` that upper-bounds all prime divisors of `n` (`= GPF(n)`),
      4. Exact rational reciprocal identity `(lpfCofactor n : ℚ) / (n : ℚ) = 1 / (lpfOf n : ℚ)`. -/
  theorem lpf_transfer_power_floor_and_terminal_reduction {a b n : ℕ}
      (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 2 ≤ n) :
      let Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
      lpfOf (a * b) = Topologies.Domains.NaturalNumbers.natMin (lpfOf a) (lpfOf b) ∧
      lpfOf n ^ Ω ≤ n ∧
      Nat.Prime (iterLPFCofactor (Ω - 1) n) ∧
      (∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
        p ≤ iterLPFCofactor (Ω - 1) n) ∧
      ((lpfCofactor n : ℚ) / (n : ℚ) = 1 / ((lpfOf n : ℚ)))
  /-- **`S02.3` Sharp First-Owner Cofactor Gap, `InverseProcession` Cofactor Roughness & Fixed-LPF Squarefree Floor:**
      1. For `n ≥ 2` with `p = lpfOf n` and `z = lpfCofactor n`, either `z = 1` (`Nat.Prime n`) or `p ≤ z ∧ p ≤ lpfOf z ∧ p * p ≤ n` (`IsProperComposite n`),
      2. If `n` has `k` distinct prime factors `p_0 < p_1 < ... < p_{k-1}`, then `(∏ i ∈ range k, p_i) ≤ n` (`2026-10-11` §5.2). -/
  theorem firstOwned_cofactor_dichotomy_and_roughness {n : ℕ} (hn : 2 ≤ n) :
      let p := lpfOf n
      let z := lpfCofactor n
      ((z = 1 ∧ Nat.Prime n) ∨
       (CompositeKnowledgeRules.IsProperComposite n ∧ p ≤ z ∧ p ≤ lpfOf z ∧ p * p ≤ n ∧
        p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n)) ∧
      (∏ q ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, q) ≤ n
  theorem composite_lpfOf_le_lpfCofactor {n : ℕ} (hc : CompositeKnowledgeRules.IsProperComposite n) :
      Nat.Prime (lpfOf n) ∧ lpfOf n ≤ lpfCofactor n ∧ lpfOf n ≤ Topologies.Domains.NaturalNumbers.isqrtExec n
  theorem odd_lpf_cell_at_most_one_hit {d x y : ℕ}
      (hd_odd : d % 2 = 1) (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1)
      (hdx : d ∣ x) (hdy : d ∣ y) (hxy_lt : x ≤ y) (h_span : y - x < 2 * d) :
      x = y
  /-- **`P(n+1)` Version 7 & `CR-PHY-001`–`004`, `006` (Anchored First-Owner Sieve, Power-Ray Termination & 4th-Power Cofactor Band):**
      1. When `∀ q ≤ m prime, q ∣ B ∧ q ∣ W_m` and `r = P_{next}(m)` (`Nat.Coprime B r`), `anchoredNewOwnerFinset B W_m r L`
         equals `{n ∈ Icc (B + 1) (B + L) | IsProperComposite n ∧ lpfOf n = r}`,
      2. If the least positive offset `s_e ∈ [1, r^e)` with `r^e ∣ (B + s_e)` satisfies `L < s_e`, then **zero** multiples of `r^f` (`f ≥ e`) lie in `[B + 1, B + L]`,
      3. Any `n = p ^ 4 * a ∈ [B + 1, B + L]` satisfies `B / (p ^ 4) + 1 ≤ a ∧ a ≤ (B + L) / (p ^ 4)`. -/
  theorem nextPrime_prefixSafe_strike_is_exact_lpf_owner
      {N W q m : ℕ} (hm1 : 1 < m) (hcop : Nat.Coprime m W)
      (h_base : ∀ r : ℕ, Nat.Prime r → r ≤ N → r ∣ W)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q)
      (hq_dvd : q ∣ m) :
      lpfOf m = q ∧ (q < m → CompositeKnowledgeRules.IsProperComposite m)
  theorem anchored_firstOwner_sieve_and_power_termination
      {m B W_m r L e s_e p a : ℕ}
      (h_divB : ∀ q : ℕ, Nat.Prime q → q ≤ m → q ∣ B ∧ (q ∣ W_m))
      (hW_only : ∀ q : ℕ, Nat.Prime q → q ∣ W_m → q ≤ m)
      (hr_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff m r) :
      anchoredNewOwnerFinset B W_m r L =
        (Finset.Icc (B + 1) (B + L)).filter (fun n => CompositeKnowledgeRules.IsProperComposite n ∧ lpfOf n = r) ∧
      (1 ≤ e → 1 ≤ s_e → s_e < r ^ e → r ^ e ∣ (B + s_e) → L < s_e →
        ∀ n ∈ Finset.Icc (B + 1) (B + L), ¬ (r ^ e ∣ n)) ∧
      (0 < p → B + 1 ≤ p ^ 4 * a → p ^ 4 * a ≤ B + L →
        B / (p ^ 4) + 1 ≤ a ∧ a ≤ (B + L) / (p ^ 4))
  /-- **`S02.1`–`S02.11` Joint 4-Regime Partition, `CC` Owner-Square Budget (`p^2 + q^2 ≤ 2M`), Symmetric Pair GCD & `pairProperOwner` Conservation:**
      For `3 ≤ M` and `R ∈ midpointOddRadiusFinset M` (`L = M - R`, `U = M + R`, `p = lpfOf L`, `q = lpfOf U`):
      1. `(midpointOddRadiusFinset M).card = (M - 1) / 2`, partitioned disjointly into `.PP, .PC, .CP, .CC`,
      2. **CC Square-Frontier Budget (`S02.5`–`S02.6`):** `(IsProperComposite L ∧ IsProperComposite U → p * p + q * q ≤ 2 * M)`,
         hence **`2 * M < p * p + q * q → Nat.Prime L ∨ Nat.Prime U`**!
      3. **Symmetric Target GCD (`S02.11`, `MISC-S02-001`):** `Nat.gcd L (2 * M) = Nat.gcd U (2 * M) ∧ Nat.gcd L (2 * M) = Nat.gcd L U`,
      4. **Paired Proper-Stage Conservation (`S02.9`):** `|R_M| = |PP_M| + ∑_{p odd prime, p^2 < 2M} #{R ∈ R_M | pairProperOwner M R = p}`. -/
  theorem jointOwner_four_regimes_square_budget_and_pairProperOwner
      {M R : ℕ} (hM : 3 ≤ M) (hR : R ∈ midpointOddRadiusFinset M) :
      let L := M - R
      let U := M + R
      let p := lpfOf L
      let q := lpfOf U
      let R_M := midpointOddRadiusFinset M
      R_M.card = (M - 1) / 2 ∧
      (classifyJointCofactorRegime M R = .PP ↔ Nat.Prime L ∧ Nat.Prime U) ∧
      (CompositeKnowledgeRules.IsProperComposite L ∧ CompositeKnowledgeRules.IsProperComposite U →
        p * p + q * q ≤ 2 * M) ∧
      (2 * M < p * p + q * q → Nat.Prime L ∨ Nat.Prime U) ∧
      Nat.gcd L (2 * M) = Nat.gcd U (2 * M) ∧ Nat.gcd L (2 * M) = Nat.gcd L U ∧
      R_M.card =
        (R_M.filter (fun r => classifyJointCofactorRegime M r = .PP)).card +
        ∑ p_st ∈ (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime,
          (R_M.filter (fun r => pairProperOwner M r = p_st)).card
  /-- **`v1.5.5` Carrier Continuity: `ScopedFTDMCarrier` LPF-Fiber Ownership & Cofactor Floor:** -/
  theorem scopedCarrier_lpfFiber_and_cofactor_laws {A q : ℕ}
      (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A) :
      ∀ n ∈ S.lpfFiber q,
        let s := S.sampleAt n
        s.lpfDivisor = q ∧ q * q ≤ n ∧ q ≤ s.lpfCofactor ∧ q * s.lpfCofactor = n
  ```

---

## `#067` — `LimitsAndBounds.PseudoLPFownershipRules`
- **Live Module:** [PseudoLPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PseudoLPFownershipRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean) (`V3-L01`, `V3-L02` One-Step LPF Cofactor Role Ladder) + **`S02` §§8–9 (`TrackA_ActiveOwnerCofactorAccounting`, `TrackF_ES_ProperSupportExcessBridge` ESR4 proper-support union/excess `S02.23`, and U1 `CP` vs. ESR5 `PC` Orientation Bridge `S02.17`–`S02.21` / `TF-S02-ORIENT-01`)**.
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.LPFownershipRules
  public import ExactSpecies.PseudoExactSpeciesDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PseudoLPFownershipRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Classifies whether stripping `lpfOf n` removes a singleton `R`-factor (`v_{lpf}(n) = 1`)
      or peels inside a higher PrimeEX power (`v_{lpf}(n) ≥ 2`). -/
  def isSingletonLPFPeel (n : ℕ) : Bool :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n) == 1

  /-- **`S02` §9.2 (`ESR4` Proper Prime Support `q < n` & Union Pair Support, `MISC-S02-006`):**
      Uses strict `q < n` so prime-self has `∅`, and unions lower/upper supports so a target-resonant prime `q ∣ 2M`
      striking both endpoints counts **once** in `pairProperSupport` (`0` single-label excess at `(9, 9)`!). -/
  def properPrimeSupport (J : Finset ℕ) (n : ℕ) : Finset ℕ :=
    (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n ∩ J).filter (· < n)

  def pairProperSupport (M R : ℕ) (J : Finset ℕ) : Finset ℕ :=
    properPrimeSupport J (M - R) ∪ properPrimeSupport J (M + R)

  /-- **Track A `U1` Upper-Prime Source Carrier `C_M = {g ∈ [M, 2M - 3] | Nat.Prime g}` & Active Nonresonant Owners (`S02` §8.1):** -/
  def upperPrimeSources (M : ℕ) : Finset ℕ :=
    (Finset.Icc M (2 * M - 3)).filter Nat.Prime

  def activeNonresonantLPFOwners (M : ℕ) : Finset ℕ :=
    ((Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec M)).filter Nat.Prime).filter
      (fun p => ¬ (p ∣ 2 * M))

  def blockedLowerCofactorCell (M p : ℕ) : Finset ℕ :=
    (Finset.Icc p (M / p)).filter (fun c =>
      Nat.Prime (2 * M - p * c) ∧ LPFownershipRules.lpfOf (p * c) = p)
  ```
- **Exported Theorems:**
  ```lean
  theorem lpf_cofactor_chain2PseudoSquare_imp_even_power
      {n : ℕ} (hc : CompositeKnowledgeRules.IsProperComposite n)
      (h_psq : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) :
      2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n) ∧
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n)) % 2 = 0
  /-- **`S02.23` (`ESR4` Proper-Support Incidence = Covered + Excess & `min = pairProperOwner` Adapter):** -/
  theorem esr4_stage_incidence_eq_covered_add_excess
      (M : ℕ) (S J : Finset ℕ) :
      let C := S.filter (fun R => (pairProperSupport M R J).Nonempty)
      (∑ q ∈ J, (S.filter (fun R => q ∈ pairProperSupport M R J)).card) =
        C.card + ∑ R ∈ C, ((pairProperSupport M R J).card - 1) ∧
      (∀ R ∈ LPFownershipRules.midpointOddRadiusFinset M,
        ∀ h_ne : (pairProperSupport M R (Finset.Icc 2 (2 * M))).Nonempty,
          (pairProperSupport M R (Finset.Icc 2 (2 * M))).min' h_ne =
            LPFownershipRules.pairProperOwner M R)
  /-- **`S02.17`–`S02.21` (`U1` Blocked Upper-Prime Nonresonance, Exact Cofactor Inversion & `CP` vs. `PC` Orientation Bridge `TF-S02-ORIENT-01`):**
      1. Every blocked upper-prime source `g ∈ upperPrimeSources M` with composite `2M - g` and `p = lpfOf (2M - g)` satisfies `¬ (p ∣ 2 * M)` and `p * p ≤ 2 * M - g ≤ M`,
      2. Exact cofactor bijection `g ↦ (2M - g) / p` gives `|PP_M| + ∑_{p ∈ activeNonresonantLPFOwners M} |blockedLowerCofactorCell M p| = |upperPrimeSources M|`,
      3. Orientation bridge: `|upperPrimeSources M| = |PP_M| + |CP_M|` and `|R_M| = |upperPrimeSources M| + |PC_M| + |CC_M|`! -/
  theorem u1_nonresonant_cofactor_inversion_and_orientation_bridge
      {M : ℕ} (hM : 3 ≤ M) :
      let R_M := LPFownershipRules.midpointOddRadiusFinset M
      let PP := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .PP)
      let PC := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .PC)
      let CP := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .CP)
      let CC := R_M.filter (fun R => LPFownershipRules.classifyJointCofactorRegime M R = .CC)
      (∀ g ∈ upperPrimeSources M, CompositeKnowledgeRules.IsProperComposite (2 * M - g) →
        LPFownershipRules.lpfOf (2 * M - g) ∈ activeNonresonantLPFOwners M) ∧
      PP.card + (∑ p ∈ activeNonresonantLPFOwners M, (blockedLowerCofactorCell M p).card) =
        (upperPrimeSources M).card ∧
      (upperPrimeSources M).card = PP.card + CP.card ∧
      R_M.card = (upperPrimeSources M).card + PC.card + CC.card
  theorem isSingletonLPFPeel_iff_and_pseudoSq_false {n : ℕ} :
      (isSingletonLPFPeel n = true ↔
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LPFownershipRules.lpfOf n) = 1) ∧
      (CompositeKnowledgeRules.IsProperComposite n →
        ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ →
        isSingletonLPFPeel n = false)
  ```

---

## `#068` — `LimitsAndBounds.GPFownershipRules`
- **Live Module:** [GPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/GPFownershipRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room formalization of Greatest Prime Factor `gpfOf n`, **One-Step Quotient-Zone Cofactor `gpfCofactor n = n / gpfOf n` (`m_{one}`) vs. Coprime GPF-Shell Precursor `gpfShellPrecursor n = n / gpfOf(n)^{v_{gpf}(n)}` (`m_{shell}`)**, `GPFAttachmentMode`, **Page 8 Above-$\sqrt{E}$ 8-Species Extinction**, **Page 13 Master Parameterized `GPF_max(τ, X)` & `N_min(τ)` Table** across Full `[2, E]`, Odd `[3, E]`, Lower MUR `[3, M-1]`, and $q_E$-Shielded carriers ([IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) pp. 6–8, 12–13, 15, 19) + **Drive `TrackF_ES_MinimumProductBounds.lean` (`profileFloorProduct`, `gpf_power_floor_le_carrier`, `gpf_two_floor_le_carrier`, `gpf_odd_floor_le_carrier`, `gpf_odd_full_power_floor_le_carrier`)** + **`2026-10-11` §§5.2, 6.2 Fixed-GPF General vs. Odd Species Floors & Physical Radius Clipping** + **`CR-HOR-001`–`004`, `CR-HOR-007`, `S02.7`, `S02.22`, and `2026-10-24` §§7–9 `ExactGapSignature` Fixed-Base Species Progression Gaps**.
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.CompositeKnowledgeRules
  public import ExactSpecies.RSC_canonicalDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules

  @[expose] public section
  ```
- **Exported Definitions & Types (Multi-Application GPF Limits, Floors, Horizons & Clipping):**
  ```lean
  /-- Greatest prime factor `gpfOf n` (`1` if `n ≤ 1`, `max'(primeSupportFinset n)` if `n ≥ 2`). -/
  def gpfOf (n : ℕ) : ℕ :=
    if h : (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).Nonempty then
      (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).max' h
    else 1

  /-- Descending `GPFSignature(n) = [(p_k, e_k), ..., (p_1, e_1)]` (`p_k > ... > p_1`, defined via `.sort (· ≤ ·).reverse` so `[IsTotal ℕ (· ≤ ·)]` synthesizes cleanly). -/
  def gpfSignature (n : ℕ) : List (ℕ × ℕ) :=
    (((ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).sort (· ≤ ·)).reverse).map
      (fun p => (p, Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))

  /-- One-step Quotient-Zone cofactor `m_{one}(n) = n / gpfOf n` (`gpfCofactor`, `GPF(m_{one}) ≤ GPF(n)`). -/
  def gpfCofactor (n : ℕ) : ℕ := n / gpfOf n

  /-- Coprime GPF-shell precursor `m_{shell}(n) = n / gpfOf(n)^{v_{gpf}(n)}` (`GPF(m_{shell}) < GPF(n)` for `m_{shell} > 1`). -/
  def gpfShellPrecursor (n : ℕ) : ℕ :=
    let p := gpfOf n
    n / (p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)

  /-- **Drive `TrackF_ES_MinimumProductBounds` Profile Floor Product:** `∏_{p ∈ support(n)} floor(p)^{v_p(n)}`. -/
  def profileFloorProduct (n : ℕ) (floor : ℕ → ℕ) : ℕ :=
    ∏ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      floor p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p

  /-- Canonical GPF attachment mode (`IdeasConvoContinued.pdf` pp. 7, 19 `PRIME_SOURCE`, `LINEAR_P_ATTACH`, `SELF_POWER_LIFT`). -/
  inductive GPFAttachmentMode where
    | UnitNeutral | PrimeSource | LinearPAttach | SelfPowerLift
    deriving DecidableEq, Repr

  def gpfAttachmentModeOf (n : ℕ) : GPFAttachmentMode :=
    if Nat.ble n 1 then .UnitNeutral else if gpfCofactor n == 1 then .PrimeSource
    else if Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (gpfOf n) == 1 then .LinearPAttach else .SelfPowerLift

  /-- Constructive integer `e`-th floor root `⌊X^{1/e}⌋` (`irootExec X e`, `O(log X)` binary halving). -/
  def irootLoop (X e lo hi : ℕ) : ℕ → ℕ
    | 0 => lo
    | fuel + 1 => cond (Nat.ble hi lo) lo (let mid := (lo + hi + 1) / 2
        cond (Nat.ble (mid ^ e) X) (irootLoop X e mid hi fuel) (irootLoop X e lo (mid - 1) fuel))

  def irootExec (X e : ℕ) : ℕ :=
    cond (Nat.beq e 0) 0 (cond (Nat.ble X 1) X (irootLoop X e 1 X (Topologies.Domains.NaturalNumbers.ilog2Exec X + 2)))

  /-- **Page 13 Master Table (`R12` Explicit 14-Species Branch-Free `natMin` Bodies): Minimum Birth `N_min` & Parameterized `GPF_max`:**
      Unifies Full `[2, E]` `(2, 3, 5)`, Odd `[3, E]` / Lower MUR `[3, M-1]` `(3, 5, 7)`, and `q_E`-shielded `(q_E, q_{E,2}, q_{E,3})`! -/
  def speciesMinBirth
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (q0 q1 q2 : ℕ) : ℕ :=
    let nm := Topologies.Domains.NaturalNumbers.natMin
    match sp with
    | .UNIT     => 1
    | .P_A      => q0
    | .P_B      => q0 * q1
    | .SQ_A     => q0 ^ 2
    | .SQ_B     => q0 ^ 4
    | .SQ_SQ    => q0 ^ 2 * q1 ^ 2
    | .C_A      => q0 ^ 3
    | .SQ_A_C_A => q0 ^ 5
    | .SQ_B_C_A => q0 ^ 7
    | .C_C      => nm (q0 ^ 3 * q1 ^ 3) (q0 ^ 5 * q1 ^ 3)
    | .P_SQ     => nm (q0 ^ 2 * q1) (q0 * q1 ^ 2)
    | .P_C      => nm (q0 ^ 3 * q1) (q0 * q1 ^ 3)
    | .SQ_C     => nm (q0 ^ 3 * q1 ^ 2) (q0 ^ 2 * q1 ^ 3)
    | .P_SQ_C   => q0 ^ 3 * q1 ^ 2 * q2

  def speciesGPFMaxBound
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14)
      (q0 q1 q2 X : ℕ) : ℕ :=
    let nm := Topologies.Domains.NaturalNumbers.natMin
    let mx := Topologies.Domains.NaturalNumbers.natMax
    match sp with
    | .UNIT     => 1
    | .P_A      => X
    | .P_B      => X / q0
    | .SQ_A     => irootExec X 2
    | .SQ_B     => irootExec X 4
    | .SQ_SQ    => irootExec (X / (q0 ^ 2)) 2
    | .C_A      => irootExec X 3
    | .SQ_A_C_A => irootExec X 5
    | .SQ_B_C_A => irootExec X 7
    | .C_C      => irootExec (X / (q0 ^ 3)) 3
    | .P_SQ     => mx (X / (q0 ^ 2)) (irootExec (X / q0) 2)
    | .P_C      => mx (X / (q0 ^ 3)) (irootExec (X / q0) 3)
    | .SQ_C     => mx (irootExec (X / (q0 ^ 3)) 2) (irootExec (X / (q0 ^ 2)) 3)
    | .P_SQ_C   => mx (X / (nm (q0 ^ 3 * q1 ^ 2) (q0 ^ 2 * q1 ^ 3)))
                     (mx (irootExec (X / (q0 ^ 3 * q1)) 2) (irootExec (X / (q0 ^ 2 * q1)) 3))

  /-- **`2026-10-11` §5.2 Fixed-GPF Species Minimum Magnitude Floors (General `(2,3,5)` vs. Odd `(3,5,7)` Domain):** -/
  def fixedGPFSpeciesMinGeneral
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) (g k_depth : ℕ) : ℕ :=
    let nm := Topologies.Domains.NaturalNumbers.natMin
    match sp with
    | .UNIT     => 1
    | .P_A      => g
    | .P_B      => nm (2 * g) (g * 2 ^ (k_depth - 1))
    | .SQ_A     => g ^ 2
    | .SQ_B     => g ^ 4
    | .SQ_SQ    => 4 * g ^ 2
    | .C_A      => g ^ 3
    | .SQ_A_C_A => g ^ 5
    | .SQ_B_C_A => g ^ 7
    | .C_C      => 8 * g ^ 3
    | .P_SQ     => nm (4 * g) (2 * g ^ 2)
    | .P_C      => nm (8 * g) (2 * g ^ 3)
    | .SQ_C     => nm (8 * g ^ 2) (4 * g ^ 3)
    | .P_SQ_C   => nm (72 * g) (nm (24 * g ^ 2) (12 * g ^ 3))

  def fixedGPFSpeciesMinOdd
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) (g k_depth : ℕ) : ℕ :=
    let nm := Topologies.Domains.NaturalNumbers.natMin
    match sp with
    | .UNIT     => 1
    | .P_A      => g
    | .P_B      => nm (3 * g) (g * 3 ^ (k_depth - 1))
    | .SQ_A     => g ^ 2
    | .SQ_B     => g ^ 4
    | .SQ_SQ    => 9 * g ^ 2
    | .C_A      => g ^ 3
    | .SQ_A_C_A => g ^ 5
    | .SQ_B_C_A => g ^ 7
    | .C_C      => 27 * g ^ 3
    | .P_SQ     => nm (9 * g) (3 * g ^ 2)
    | .P_C      => nm (27 * g) (3 * g ^ 3)
    | .SQ_C     => nm (27 * g ^ 2) (9 * g ^ 3)
    | .P_SQ_C   => nm (675 * g) (nm (135 * g ^ 2) (45 * g ^ 3))

  /-- **`2026-10-11` §6.2 Species-Clipped Physical Radius Interval `[natMax 0 (B_min - M), M - A_min]`:** -/
  def speciesClippedRadiusWindow (M A_min B_min : ℕ) : Finset ℕ :=
    Finset.Icc (Topologies.Domains.NaturalNumbers.natMax 0 (B_min - M)) (M - A_min)

  /-- **`S02.22` (`ESR3` Placed Lower-Endpoint GPF Fiber, `MISC-S02-004`):**
      Partitions placed physical radii `S` by `g_lowerGPF = gpfOf (M - R)` (kept strictly distinct from upper prime source `g_upperPrimeSource`!). -/
  def lowerEndpointGPFFiber (M : ℕ) (S : Finset ℕ) (g_lowerGPF : ℕ) : Finset ℕ :=
    S.filter (fun R => gpfOf (M - R) = g_lowerGPF)

  /-- **`2026-10-24` §7.1 Four Distinct Semiprime Distance Origins (`pq`, `pq - 1`, `p(q - 1)`, `p(q - 1) - 1`):** -/
  def zeroOriginDestination (p q : ℕ) : ℕ := p * q
  def zeroOriginPrefixCount (p q : ℕ) : ℕ := p * q - 1
  def basePrimePhysicalStep (p q : ℕ) : ℕ := p * (q - 1)
  def basePrimeInteriorGap  (p q : ℕ) : ℕ := p * (q - 1) - 1

  /-- Maximum GPF over a finite window `W : Finset ℕ`. -/
  def windowGPFMax (W : Finset ℕ) : ℕ :=
    W.sup gpfOf
  ```
- **Exported Theorems (`IdeasConvoContinued.pdf`, `TrackF_ES_MinimumProductBounds`, `CR-HOR-001`–`007` & `S02`):**
  ```lean
  theorem gpfOf_prime_and_dvd {n : ℕ} (hn : 2 ≤ n) :
      Nat.Prime (gpfOf n) ∧ gpfOf n ∣ n ∧ gpfOf n * gpfCofactor n = n ∧
      gpfCofactor n =
        gpfShellPrecursor n * (gpfOf n) ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (gpfOf n) - 1)
  theorem gpfCofactor_eq_one_iff_prime {n : ℕ} (hn : 2 ≤ n) :
      gpfCofactor n = 1 ↔ n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  /-- **`CR-OWN-001` Multiplicative GPF Transfer & Dual LPF–GPF Depth Envelope (`2026-10-12` §3.3):**
      1. `gpfOf (a * b) = natMax (gpfOf a) (gpfOf b)` for `a, b ≥ 2`,
      2. `n.minFac ^ bigOmega n ≤ n ∧ n ≤ gpfOf n ^ bigOmega n` (`a^k ≤ n ≤ b^k`). -/
  theorem gpfOf_mul_transfer_and_dual_depth_envelope {a b n : ℕ}
      (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 2 ≤ n) :
      let Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
      gpfOf (a * b) = Topologies.Domains.NaturalNumbers.natMax (gpfOf a) (gpfOf b) ∧
      n.minFac ^ Ω ≤ n ∧ n ≤ gpfOf n ^ Ω
  /-- **Drive `TrackF_ES_MinimumProductBounds.lean` Native GPF Product Floors (`2026-10-11` §5.1 & `S02` §7):**
      For `2 ≤ n`, `g = gpfOf n`, `v = eDepthExec n g`, `Ω = bigOmega n`:
      1. `(∀ p ∈ support, floor p ≤ p) → profileFloorProduct n floor ≤ n`,
      2. Root-power tail floor (`gpf_power_floor_le_carrier`): `(∀ p ∈ support.erase g, b ≤ p) → g ^ v * b ^ (Ω - v) ≤ n`,
      3. General linear floor (`gpf_two_floor_le_carrier`): `g * 2 ^ (Ω - 1) ≤ n`,
      4. Odd linear & full-power floors (`gpf_odd_floor_le_carrier`, `gpf_odd_full_power_floor_le_carrier`):
         `n % 2 = 1 → g * 3 ^ (Ω - 1) ≤ n ∧ g ^ v * 3 ^ (Ω - v) ≤ n`. -/
  theorem trackF_gpf_minimum_product_floors {n b : ℕ}
      (hn : 2 ≤ n) (floor : ℕ → ℕ) :
      let supp := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
      let g := gpfOf n
      let v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n g
      let Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
      ((∀ p ∈ supp, floor p ≤ p) → profileFloorProduct n floor ≤ n) ∧
      ((∀ p ∈ supp.erase g, b ≤ p) → g ^ v * b ^ (Ω - v) ≤ n) ∧
      g * 2 ^ (Ω - 1) ≤ n ∧
      (n % 2 = 1 → g * 3 ^ (Ω - 1) ≤ n ∧ g ^ v * 3 ^ (Ω - v) ≤ n)
  /-- **`S02.7`, `CR-HOR-001`–`002` & `CR-HOR-004` (Dual Square-Boundary Semiprime Placement, Turnover & Higher-Pattern GPF Ceiling):**
      1. For primes `p < g`, `p * p < p * g ∧ p * g < g * g`, `(p * g).minFac = p`, and `gpfOf (p * g) = g` (`S02.7`),
      2. First larger-source turnover (`CR-HOR-002`): for primes `p_n < p_next`, `p_n * p_n < p_n * p_next ∧ (p_n * p_next).minFac = p_n ∧ gpfOf (p_n * p_next) = p_next`,
      3. Higher fixed-pattern GPF horizon (`CR-HOR-004`): any `n ≥ 2` with `gpfOf n = g` satisfies `n ≤ g ^ bigOmega n`,
         and for descending sources `q_i ≤ cap_i ≤ g`, `(∏ i ∈ I, q_i ^ e_i) ≤ (∏ i ∈ I, cap_i ^ e_i) ∧ (∏ i ∈ I, cap_i ^ e_i) ≤ g ^ (∑ i ∈ I, e_i)`. -/
  theorem dual_square_boundary_and_higher_pattern_gpf_horizons
      {p g p_next : ℕ} (hp : Nat.Prime p) (hg : Nat.Prime g) (hp_next : Nat.Prime p_next)
      (hpg : p < g) (h_succ : g < p_next)
      (I : Finset ℕ) (q_src cap e : ℕ → ℕ)
      (h_dom : ∀ i ∈ I, q_src i ≤ cap i ∧ cap i ≤ g) :
      (p * p < p * g ∧ p * g < g * g ∧ (p * g).minFac = p ∧ gpfOf (p * g) = g) ∧
      (g * g < g * p_next ∧ (g * p_next).minFac = g ∧ gpfOf (g * p_next) = p_next) ∧
      (∏ i ∈ I, q_src i ^ e i) ≤ (∏ i ∈ I, cap i ^ e i) ∧
      (∏ i ∈ I, cap i ^ e i) ≤ g ^ (∑ i ∈ I, e i)
  /-- **Page 7 Exact Quotient-Zone Bijection (`n = m * p ≤ E ↔ gpfOf m ≤ p ∧ p ≤ E / m`):** -/
  theorem gpf_quotient_zone_bijection {n E : ℕ} (hc : CompositeKnowledgeRules.IsProperComposite n) (hnE : n ≤ E) :
      let p := gpfOf n
      let m := gpfCofactor n
      2 ≤ m ∧ gpfOf m ≤ p ∧ p ≤ E / m
  /-- **Page 8 Key Structural Takeaway 1 (Above-`√E` 8-Species Extinction Theorem):**
      Any composite `n ≤ E` with `gpfOf n > isqrtExec E` has `v_{gpf}(n) = 1` (`k ≥ 1`), so all 8 `k = 0` composite species
      (`.SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .SQ_C`) are identically empty on `{n ≤ E | gpfOf n > √E}`! -/
  theorem above_sqrt_eight_k_zero_species_extinction {n E : ℕ}
      (hc : CompositeKnowledgeRules.IsProperComposite n) (hnE : n ≤ E)
      (h_gt_sqrt : Topologies.Domains.NaturalNumbers.isqrtExec E < gpfOf n) :
      let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
      sp = .P_B ∨ sp = .P_SQ ∨ sp = .P_C ∨ sp = .P_SQ_C
  /-- **Page 13 Master Parameterized `GPF_max` Soundness & `2026-10-11` §§5.2, 6.2 Fixed-GPF Floors + Physical Radius Clipping:**
      1. Carrier-parameterized upper/lower limits `speciesMinBirth sp q0 q1 q2 ≤ n ∧ gpfOf n ≤ speciesGPFMaxBound sp q0 q1 q2 X`,
      2. Fixed-GPF species floors (`fixedGPFSpeciesMinGeneral` & `fixedGPFSpeciesMinOdd`, including both `(2,1)` squarelike orientations `q^2 g` vs. `q g^2`),
      3. Physical MUR clipping (`2026-10-11` §6.2): if `A_min ≤ M - R` and `B_min ≤ M + R` (`R ≤ M`), then `R ∈ speciesClippedRadiusWindow M A_min B_min`,
         and if `2 * M < A_min + B_min`, no such `R` exists (`∅`)!
      4. `S02.22` (`ESR3`): `S.card = ∑ g ∈ S.image (fun R => gpfOf (M - R)), (lowerEndpointGPFFiber M S g).card`. -/
  theorem speciesGPFMaxBound_sound {q0 q1 q2 X n : ℕ}
      (hq : 2 ≤ q0 ∧ q0 < q1 ∧ q1 < q2) (hn2 : 2 ≤ n) (hnX : n ≤ X)
      (h_elig : ∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
        p = q0 ∨ p = q1 ∨ q2 ≤ p) :
      let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
      speciesMinBirth sp q0 q1 q2 ≤ n ∧
      gpfOf n ≤ speciesGPFMaxBound sp q0 q1 q2 X
  theorem fixedGPFSpeciesMin_and_physical_radius_clipping
      {n M R A_min B_min : ℕ} (S : Finset ℕ) (hn2 : 2 ≤ n) :
      let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
      let g := gpfOf n
      let Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
      fixedGPFSpeciesMinGeneral sp g Ω ≤ n ∧
      (n % 2 = 1 → fixedGPFSpeciesMinOdd sp g Ω ≤ n) ∧
      (R ≤ M → A_min ≤ M - R → B_min ≤ M + R → R ∈ speciesClippedRadiusWindow M A_min B_min) ∧
      (2 * M < A_min + B_min → ¬ (R ≤ M ∧ A_min ≤ M - R ∧ B_min ≤ M + R)) ∧
      S.card = ∑ g_lo ∈ S.image (fun r => gpfOf (M - r)), (lowerEndpointGPFFiber M S g_lo).card
  /-- **`2026-10-24` §§7–9 & `CR-HOR-007` Fixed-Base Varying-Prime `ExactGapSignature` Progression & Pure-Power Spacing:**
      For `1 ≤ B`, `1 ≤ e`, and `1 ≤ q₁ < q₂`:
      1. `B * q₂ ^ e - B * q₁ ^ e = B * (q₂ ^ e - q₁ ^ e)` and open-interior gap `(B * q₂ ^ e - B * q₁ ^ e - 1) = B * (q₂ ^ e - q₁ ^ e) - 1`,
      2. Fixed-GPF/cofactor semiprime specialization (`e = 1, B = p`): `(p * q₂ - p * q₁ - 1) = p * (q₂ - q₁) - 1`,
      3. Pure prime-power spacing (`CR-HOR-007`): `q₂ ^ (e + 1) - q₂ ^ e = q₂ ^ e * (q₂ - 1)`. -/
  theorem fixedBase_species_progression_gap_and_power_step
      {B e p q₁ q₂ : ℕ} (hB : 1 ≤ B) (he : 1 ≤ e) (hp : 1 ≤ p) (hq : 1 ≤ q₁ ∧ q₁ < q₂) :
      B * q₂ ^ e - B * q₁ ^ e = B * (q₂ ^ e - q₁ ^ e) ∧
      B * q₂ ^ e - B * q₁ ^ e - 1 = B * (q₂ ^ e - q₁ ^ e) - 1 ∧
      p * q₂ - p * q₁ - 1 = p * (q₂ - q₁) - 1 ∧
      q₂ ^ (e + 1) - q₂ ^ e = q₂ ^ e * (q₂ - 1)
  theorem composite_rough_gpfCofactor_ge_stage_next
      {W_s q_next n : ℕ}
      (hq_min : ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ W_s) → q_next ≤ p)
      (h_cop : Nat.Coprime n W_s)
      (hc : CompositeKnowledgeRules.IsProperComposite n) :
      q_next ≤ gpfCofactor n ∧ q_next ≤ gpfOf n
  theorem gpfFiber_pairwise_disjoint {W : Finset ℕ} {q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
      Disjoint (W.filter (fun n => gpfOf n = q₁)) (W.filter (fun n => gpfOf n = q₂))
  /-- **`P_n+1` Part II Version 11 (Fixed-Largest-Prime `GPF = q = P_{n+1}` Semiprime Creation Rule):**
      Let `S_n = (Finset.Icc 2 p_n).filter Nat.Prime` be the `n` primes `≤ p_n` and `q = P_{n+1}` (`IsNextPrimeAboveCutoff p_n q`):
      1. The mixed semiprimes (`PureP(2)` / `.P_B` with `k = 2`) having `gpfOf m = q` are `{p_i * q | p_i ∈ S_n}` of exact cardinality `S_n.card` (`= n`),
         each retaining its smaller first-owner `(p_i * q).minFac = p_i < q`, and
      2. Including pure square `q * q` (`.SQ_A`, `(q * q).minFac = q`) yields `S_n.card + 1` (`= n + 1`) total `Ω = 2` integers with `gpfOf m = q`! -/
  theorem gpf_stage_semiprime_creation_count {p_n q : ℕ}
      (hp : Nat.Prime p_n)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff p_n q) :
      let S_n := (Finset.Icc 2 p_n).filter Nat.Prime
      let mixedGPFq := (Finset.Icc 2 (q * q)).filter
        (fun m => ExactSpecies.RSC_canonicalDefinitions.IsPurePk 2 m ∧ gpfOf m = q)
      let allOmega2GPFq := (Finset.Icc 2 (q * q)).filter
        (fun m => Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega m = 2 ∧ gpfOf m = q)
      mixedGPFq = S_n.image (fun p_i => p_i * q) ∧
      mixedGPFq.card = S_n.card ∧
      allOmega2GPFq = insert (q * q) mixedGPFq ∧
      allOmega2GPFq.card = S_n.card + 1
  /-- **`v1.5.5` Carrier Continuity: `ScopedFTDMCarrier` Below-Birth Extinction & `speciesGPFMaxBound` Clipping:** -/
  theorem scopedCarrier_speciesBirth_and_gpfMax_clip {A q0 q1 q2 X : ℕ}
      (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
      (hq : 2 ≤ q0 ∧ q0 < q1 ∧ q1 < q2)
      (h_elig : ∀ n ∈ S.carrier, n ≤ X ∧
        ∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
          p = q0 ∨ p = q1 ∨ q2 ≤ p)
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) :
      (X < speciesMinBirth sp q0 q1 q2 → S.speciesFiber sp = ∅) ∧
      (∀ n ∈ S.speciesFiber sp, (S.sampleAt n).gpfDivisor ≤ speciesGPFMaxBound sp q0 q1 q2 X)
  theorem gpfOf_eq_gpfMaxPrime (n : ℕ) :
      gpfOf n = FlickerWaveform.ExactFlicker.gpfMaxPrime n := rfl
  theorem gpfAttachmentModeOf_and_windowGPFMax_spec {n : ℕ} (W : Finset ℕ) :
      (n ≤ 1 → gpfAttachmentModeOf n = .UnitNeutral) ∧
      (2 ≤ n → (gpfAttachmentModeOf n = .PrimeSource ↔
        n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)) ∧
      (2 ≤ n → ¬ Nat.Prime n → (gpfAttachmentModeOf n = .LinearPAttach ↔
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (gpfOf n) = 1)) ∧
      (2 ≤ n → (gpfAttachmentModeOf n = .SelfPowerLift ↔
        2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (gpfOf n))) ∧
      (∀ x ∈ W, gpfOf x ≤ windowGPFMax W)
  ```

---

## `#069` — `LimitsAndBounds.PseudoGPFownershipRules`
- **Live Module:** [PseudoGPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PseudoGPFownershipRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of **`2026-10-24` §§1–3 `LPFSignature` / `GPFSignature` Reversal Symmetry**, **`CR-OWN-002` Disjoint `(LPF, GPF)` Joint Shells**, **`LPF = GPF` Pure-Prime-Power Criterion**, **CC-07 `(I, D)` Same/Distinct-Source `SQ/C` Counts** (`2026-10-19` Note 03/05 §3), and **`CR-COM-003`–`007` + `CR-HOR-005`–`006` CatalanRefocus Construction-History Multiplicity, Telescoping Surplus, & Alternate-History Onset Limits** (`r^4 g < min(r p^4 g, r g^4)`, `r p^4 g < r g^4 ↔ p^4 < g^3`, `CHG-S6-01`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.GPFownershipRules
  public import LimitsAndBounds.PseudoLPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PseudoGPFownershipRules

  @[expose] public section
  ```
- **Exported Definitions & Types (`ExactSignature` Symmetry, Joint Shells & Alternate-History Onsets):**
  ```lean
  def isSinglePrimePowerTower (n : ℕ) : Prop :=
    2 ≤ n ∧ LPFownershipRules.lpfOf n = GPFownershipRules.gpfOf n

  /-- **`CR-OWN-002` Bounded Joint `(r, g)` Owner Shell `J_{r, g}(H) = {2 ≤ n ≤ H | lpfOf n = r ∧ gpfOf n = g}`:** -/
  def jointOwnerShellFinset (r g H : ℕ) : Finset ℕ :=
    (Finset.Icc 2 H).filter (fun n =>
      LPFownershipRules.lpfOf n = r ∧ GPFownershipRules.gpfOf n = g)

  /-- Structural 2-argument integer partition recurrence `partAux n k` (`0` `decide`) & `partExec b = p(b)`. -/
  def partAux : ℕ → ℕ → ℕ
    | 0, _ => 1
    | _ + 1, 0 => 0
    | n + 1, k + 1 =>
      partAux (n + 1) k + (if Nat.ble k n then partAux (n - k) (k + 1) else 0)

  def partExec (b : ℕ) : ℕ := partAux b b

  /-- **`CR-COM-003` Local & Global Construction-History Multiplicity `m(n) = ∏_{p ∣ n} p(b(v_p(n)))` & Surplus `s(n) = m(n) - 1`:**
      Counts unordered groupings of same-prime elementary square blocks (`sqExp`), never duplicating canonical integers! -/
  def localHistoryCount (e : ℕ) : ℕ :=
    partExec (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e)

  def historyMultiplicity (n : ℕ) : ℕ :=
    ∏ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      localHistoryCount (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)

  def historySurplus (n : ℕ) : ℕ :=
    historyMultiplicity n - 1

  /-- **`CR-HOR-006` Source-Located Alternate-History Minimum Threshold `N_min(r, g | p)` (`r ≤ p ≤ g`, `r < g`):** -/
  def altHistoryMinOnset (r g p : ℕ) : ℕ :=
    if r == g then r ^ 4
    else if p == r then (r ^ 4) * g
    else if p == g then r * (g ^ 4)
    else r * (p ^ 4) * g

  /-- **`2026-10-19` Note 03/05 §3 Exact `(I, D)` Same-Source vs. Distinct-Source `SQ/C` Pair Counts:** -/
  def sqCubeSameAndDistinctCounts (n : ℕ) : ℕ × ℕ :=
    let I_cnt := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).s
    let A_cnt := (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).filter
      (fun p => 1 ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)) |>.card
    let C_cnt := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell
    (I_cnt, A_cnt * C_cnt - I_cnt)
  ```
- **Exported Theorems:**
  ```lean
  theorem isSinglePrimePowerTower_iff_omega_eq_one {n : ℕ} (hn : 2 ≤ n) :
      isSinglePrimePowerTower n ↔
        (let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
         I.k + I.j0 + I.ell = 1)
  theorem lpfOf_lt_gpfOf_of_multiPrime {n : ℕ} (hn : 2 ≤ n)
      (h_multi : 2 ≤ (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).card) :
      LPFownershipRules.lpfOf n < GPFownershipRules.gpfOf n
  /-- **`2026-10-24` §§1–3 `GPFSignature = reverse(LPFSignature)` Symmetry & Joint-Shell Partition (`CR-OWN-002`):**
      1. `gpfSignature n = (lpfSignature n).reverse`, and multiplying `p ^ e` in either traversal order recovers `n`,
      2. `[2, H]` partitions disjointly across `jointOwnerShellFinset r g H` (`r ≤ g` primes). -/
  theorem gpfSignature_eq_reverse_lpfSignature_and_joint_partition {n H : ℕ} (hn : 1 ≤ n) :
      GPFownershipRules.gpfSignature n = (LPFownershipRules.lpfSignature n).reverse ∧
      ((LPFownershipRules.lpfSignature n).map (fun pe => pe.1 ^ pe.2)).prod = n ∧
      ((GPFownershipRules.gpfSignature n).map (fun pe => pe.1 ^ pe.2)).prod = n ∧
      (Finset.Icc 2 H).card =
        ∑ r ∈ (Finset.Icc 2 H).filter Nat.Prime,
          ∑ g ∈ (Finset.Icc r H).filter Nat.Prime,
            (jointOwnerShellFinset r g H).card
  /-- **`CR-COM-006`–`007` & `CR-HOR-005`–`006` (Telescoping Surplus Reversal Invariance & Exact Alternate-History Onsets, `CHG-S6-01`):**
      1. `localHistoryCount e > 1 ↔ e = 4 ∨ 6 ≤ e` (`e = 5` has `localHistoryCount 5 = 1`!),
      2. LPF-first and GPF-first telescoping sums both equal `historySurplus n = historyMultiplicity n - 1`,
      3. In any joint shell `r < g` (`n ∈ jointOwnerShellFinset r g H`), `1 < historyMultiplicity n → r ^ 4 * g ≤ n`,
         and if `1 < localHistoryCount (eDepthExec n p)` at prime `r ≤ p ≤ g`, then `altHistoryMinOnset r g p ≤ n`,
         with `r ^ 4 * g < r * p ^ 4 * g ∧ r ^ 4 * g < r * g ^ 4` and exact comparison `r * p ^ 4 * g < r * g ^ 4 ↔ p ^ 4 < g ^ 3` (`(2,3,5)` vs. `(3,5,7)`)! -/
  theorem historySurplus_telescoping_and_altHistory_onsets
      {n H r p g e : ℕ} (hn : 2 ≤ n) :
      (1 < localHistoryCount e ↔ e = 4 ∨ 6 ≤ e) ∧
      (let hs := (LPFownershipRules.lpfSignature n).map (fun pe => localHistoryCount pe.2)
       hs.prod - 1 = historySurplus n ∧ hs.reverse.prod - 1 = historySurplus n) ∧
      (r < g → n ∈ jointOwnerShellFinset r g H → 1 < historyMultiplicity n → r ^ 4 * g ≤ n) ∧
      (Nat.Prime p → r ≤ p → p ≤ g → n ∈ jointOwnerShellFinset r g H →
        1 < localHistoryCount (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) →
        altHistoryMinOnset r g p ≤ n) ∧
      (2 ≤ r → r < p → p < g →
        r ^ 4 * g < r * (p ^ 4) * g ∧ r ^ 4 * g < r * (g ^ 4) ∧
        (r * (p ^ 4) * g < r * (g ^ 4) ↔ p ^ 4 < g ^ 3))
  theorem sqCubeSameAndDistinctCounts_sum_eq_prod (n : ℕ) :
      let p := sqCubeSameAndDistinctCounts n
      let A_cnt := ((ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).filter
        (fun q => 1 ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q))).card
      let C_cnt := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell
      p.1 = (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).s ∧
      p.1 + p.2 = A_cnt * C_cnt
  ```

---

## `#070` — `LimitsAndBounds.UniversalModularRestrictions`
- **Live Module:** [UniversalModularRestrictions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/UniversalModularRestrictions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Universal mod-3, mod-4, mod-6, mod-8, mod-12, and mod-24 square/cube exclusions (`TP-CC.pdf` Section 4 + `ModularSignatures`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.CompositeKnowledgeRules
  public import Topologies.ModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.UniversalModularRestrictions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Residue `r` modulo `W` is universally Square-Immune if no `T : ℕ` satisfies `(T * T) % W = r % W`. -/
  def IsSquareImmuneResidue (W r : ℕ) : Prop :=
    ∀ T : ℕ, (T * T) % W ≠ r % W
  ```
- **Exported Theorems:**
  ```lean
  theorem mod6_five_isSquareImmune : IsSquareImmuneResidue 6 5
  theorem mod12_five_seven_eleven_areSquareImmune :
      IsSquareImmuneResidue 12 5 ∧ IsSquareImmuneResidue 12 7 ∧ IsSquareImmuneResidue 12 11
  theorem odd_sq_mod8_eq_one {T : ℕ} (hOdd : T % 2 = 1) : (T * T) % 8 = 1
  ```

---

## `#071` — `LimitsAndBounds.LocalModularRestrictions`
- **Live Module:** [LocalModularRestrictions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/LocalModularRestrictions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **`Step253b` Simultaneous Square-Free & Cube-Free MUR Lane Extinction** ([ResearchConvoBisections.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/ResearchConvoBisections.pdf) pp. 33–34, 45, 74–75: `powerFreeMURLaneSet W_s M` covering `79.71%` at $P_7\#$ and **`91.57%` (`≥ 346,755 / 378,675`) of MUR-safe lanes at $P_8\#$**, permanently extinguishing `.SQ_A`, `.SQ_B`, `.SQ_SQ`, `.C_A`, and pure `.C_C` across all waves $t \in \mathbb{N}$ to $\infty$) + `TP-CC.pdf` p. 18 `power_free_lanes`.
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.UniversalModularRestrictions
  public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.LocalModularRestrictions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Power-free unit residue lanes modulo `W`: unit residues in `[0, W)` that are neither unit QRs nor unit cubes mod `W`. -/
  def powerFreeUnitLanes (W : ℕ) : Finset ℕ :=
    (Topologies.ModularTopologies.unitResidueFinset W).filter (fun r =>
      r ∉ Topologies.ModularSignatures.unitQuadraticResidues W ∧
      r ∉ Topologies.ModularSignatures.unitCubicResidues W)

  /-- **`Step253b.powerFreeMURLaneSet` (`ResearchConvoBisections.pdf` p. 75):**
      Bilateral MUR-safe residue radii `r ∈ [0, W_s)` around midpoint `M` whose upper mirror `(M + r) % W_s`
      lies in `powerFreeUnitLanes W_s` (`79.71%` of MUR-safe lanes at `P_7#` and `91.57%` at `P_8#`). -/
  def powerFreeMURLaneSet (W_s M : ℕ) : Finset ℕ :=
    (Finset.range W_s).filter (fun r =>
      Nat.Coprime (Topologies.ModularTopologies.modularReflect W_s M r) W_s ∧
      (M + r) % W_s ∈ powerFreeUnitLanes W_s)

  /-- Projects `#064`'s `FTDMLocalWindowSet` onto power-free unit lanes modulo `W_s`, retaining `(waveQuot, waveSlot)` quotients and RSC samples (`PREF-1/2/4`). -/
  def filterWindowPowerFreeMURLanes {A lo hi : ℕ}
      (L : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMLocalWindowSet A lo hi) (W_s : ℕ) :
      Finset (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A) :=
    (L.carrier.filter (fun n => n % W_s ∈ powerFreeUnitLanes W_s)).image L.sampleAt

  /-- Composable `ScopedFTDMCarrier` filter onto power-free unit lanes modulo `W_s` (`v1.5.5` Carrier Continuity Lock, zero `decide`). -/
  def scopeCarrierPowerFreeMURLanes {A : ℕ}
      (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A) (W_s : ℕ) :
      FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A :=
    S.filterBy (fun s => if s.n % W_s ∈ powerFreeUnitLanes W_s then true else false)
  ```
- **Exported Theorems:**
  ```lean
  theorem powerFreeUnitLane_excludes_chain2_and_pure_cubes {W n : ℕ}
      (hW : 2 ≤ W) (h_lane : n % W ∈ powerFreeUnitLanes W) :
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_SQ ∧
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n ≠ .PS_C
  /-- **`Step253b` Simultaneous Square & Pure-Cube Extinction Across All Waves `t ∈ ℕ` to `∞` (`ResearchConvoBisections.pdf` pp. 34, 75):**
      For any `2 ≤ W_s`, any lane `r ∈ powerFreeMURLaneSet W_s M`, and **every wave index `t : ℕ`** with `2 ≤ M + (t * W_s + r)`,
      the upper target `X_U = M + (t * W_s + r)` is never a perfect square (`T^2`) and never a perfect cube (`C^3`),
      extinguishing `.SQ_A`, `.SQ_B`, `.SQ_SQ`, `.C_A`, and all `s = 0` `.C_C` (`p_1^3 ⋯ p_ℓ^3`) across all waves to `∞`
      (note: `.C_C` with `s ≥ 1`, e.g. `q_1^5 * q_2^3`, requires `1 ≤ (indexedRSC5Of X_U).s` and cannot appear below `q_1^5 * q_2^3`)! -/
  theorem powerFreeMURLaneSet_simultaneous_five_species_extinction
      {W_s M r t : ℕ} (hW : 2 ≤ W_s) (hr : r ∈ powerFreeMURLaneSet W_s M)
      (h2 : 2 ≤ M + (t * W_s + r)) :
      let X_U := M + (t * W_s + r)
      let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf X_U
      let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of X_U
      (∀ T : ℕ, X_U ≠ T ^ 2) ∧
      (∀ C : ℕ, X_U ≠ C ^ 3) ∧
      sp ≠ .SQ_A ∧ sp ≠ .SQ_B ∧ sp ≠ .SQ_SQ ∧ sp ≠ .C_A ∧
      (sp = .C_C → 1 ≤ I.s)
  /-- **`v1.5.5` Carrier Continuity: Simultaneous `.PS_SQ` & Five-Species Fiber Extinction on `scopeCarrierPowerFreeMURLanes S W_s`:** -/
  theorem scopeCarrierPowerFreeMURLanes_five_species_empty {A W_s : ℕ}
      (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
      (hW : 2 ≤ W_s) :
      let S_pf := scopeCarrierPowerFreeMURLanes S W_s
      S_pf.pseudo9Fiber .PS_SQ = ∅ ∧
      S_pf.speciesFiber .SQ_A = ∅ ∧
      S_pf.speciesFiber .SQ_B = ∅ ∧
      S_pf.speciesFiber .SQ_SQ = ∅ ∧
      S_pf.speciesFiber .C_A = ∅ ∧
      (∀ n ∈ S_pf.speciesFiber .C_C, 1 ≤ (S_pf.sampleAt n).rsc5.s)
  ```

---

## `#072` — `LimitsAndBounds.UniversalExactSpeciesDensities`
- **Live Module:** [UniversalExactSpeciesDensities.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/UniversalExactSpeciesDensities.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Pure discrete `ℕ` cumulative counting identities from [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) p. 14 §§1–4 (**Exact Single-Source Prime-Power Root Counts, Mod-6 Wheel Cap `Π_6(y)`, Closed `SQ/SQ` Odd-Square Identity, Disjoint GPF-Stage `PureP(k)` Sums, and Pairwise-Coprime `(R, S_0^2, K_odd)` Exact Sums & Discrete Floor Ceilings** — **excluding** the 3 tail-dropped rough constants `⌊(⌊X^{1/3}/3⌋-1)/2⌋`, `0.145 X^{1/2}`, and `0.0224 X` caught in our mathematical audit!).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.GPFownershipRules
  public import LimitsAndBounds.PseudoGPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.UniversalExactSpeciesDensities

  @[expose] public section
  ```
- **Exported Definitions & Types (`IdeasConvoContinued.pdf` p. 14 §§1–4):**
  ```lean
  /-- Exact species prefix count `N_sp(X) = #{n ∈ [1, X] | exactSpeciesOf n = sp}` and odd-carrier count on `[3, X]`. -/
  def exactSpeciesPrefixCount
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) (X : ℕ) : ℕ :=
    ((Finset.Icc 1 X).filter (fun n => ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)).card

  def oddSpeciesPrefixCount
      (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) (X : ℕ) : ℕ :=
    ((Finset.Icc 3 X).filter (fun n =>
      n % 2 = 1 ∧ ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = sp)).card

  /-- Odd prime count `π_{odd}(y) = #{3 ≤ p ≤ y | Nat.Prime p}` and `ℕ`-safe mod-6 wheel cap `Π_6(y) = 1 + (y + 1)/6 + (y - 1)/6` (`p. 14`). -/
  def piOddExec (y : ℕ) : ℕ := ((Finset.Icc 3 y).filter Nat.Prime).card
  def wheel6OddPrimeCap (y : ℕ) : ℕ := 1 + (y + 1) / 6 + (y - 1) / 6

  /-- Exact odd-rail strike count `H_m^{odd}(A, B) = ⌊(B + m)/(2m)⌋ - ⌊(A + m - 1)/(2m)⌋` (`IdeasConvoContinued.pdf` p. 5, zero `ℤ` underflow!). -/
  def oddRailStrikeCount (m A B : ℕ) : ℕ :=
    (B + m) / (2 * m) - (A + m - 1) / (2 * m)

  /-- **`2026-10-11` §§4.2–4.3, `2026-10-12` §3.4 & `CR-COM-001`–`004` Fixed-GPF Shell Combinatorial Capacities:**
      - `gpfDepthAllCount n k = C(n + k - 2, k - 1)` (`A(n, k)` all products at GPF `P_n` and depth `Ω = k`),
      - `gpfDepthSquarefreeCount n k = C(n - 1, k - 1)` (`S(n, k)` squarefree products at GPF `P_n` and depth `k`),
      - `gpfDepthRepeatedCount n k = A(n, k) - S(n, k)` (`R(n, k)` repeated-prime products at depth `k`),
      - `gpfSignatureMultinomialCount m d mults = C(m, d - 1) * d! / ∏_{c ∈ mults} c!` (`D_g(E)` for `m = n - 1` full vs. `m = n - 2` odd Catalan). -/
  def gpfDepthAllCount (n k : ℕ) : ℕ := Nat.choose (n + k - 2) (k - 1)
  def gpfDepthSquarefreeCount (n k : ℕ) : ℕ := Nat.choose (n - 1) (k - 1)
  def gpfDepthRepeatedCount (n k : ℕ) : ℕ := gpfDepthAllCount n k - gpfDepthSquarefreeCount n k

  def gpfSignatureMultinomialCount (m d : ℕ) (mults : List ℕ) : ℕ :=
    (Nat.choose m (d - 1) * Nat.factorial d) /
      (mults.map Nat.factorial).prod

  /-- **`BC02R` & `BC17` Joint `(LPF = ℓ, GPF = g)` Interior-Prime Count, `(k, t)` Support-Depth Count & Multiset Pattern Count (`Native Prime Generation` §12):** -/
  def interiorPrimeCount (ℓ g : ℕ) : ℕ :=
    ((Finset.Ioo ℓ g).filter Nat.Prime).card

  def jointLPFGPFSupportDepthCount (ℓ g k t : ℕ) : ℕ :=
    Nat.choose (interiorPrimeCount ℓ g) (k - 2) * Nat.choose (t - 1) (k - 1)

  def jointLPFGPFPatternCount (ℓ g k : ℕ) (mults : List ℕ) : ℕ :=
    (Nat.choose (interiorPrimeCount ℓ g) (k - 2) * Nat.factorial k) /
      (mults.map Nat.factorial).prod
  ```
- **Exported Theorems (`IdeasConvoContinued.pdf` pp. 5, 14 & Fixed-GPF / Bounded-LPF / Joint `(LPF, GPF)` Shell Identities):**
  ```lean
  theorem chain2_prefix_count_eq_isqrtExec_sub_one {X : ℕ} (hX : 1 ≤ X) :
      exactSpeciesPrefixCount .SQ_A X + exactSpeciesPrefixCount .SQ_B X + exactSpeciesPrefixCount .SQ_SQ X =
        Topologies.Domains.NaturalNumbers.isqrtExec X - 1
  theorem sqa_prefix_count_eq_primes_le_isqrtExec (X : ℕ) :
      exactSpeciesPrefixCount .SQ_A X =
        ((Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec X)).filter Nat.Prime).card
  /-- **Page 14 §§1–2: Mod-6 Wheel Cap, Single-Source Root Formulas & Exact Closed `SQ/SQ` Odd Identity (`60 - 29 - 6 = 25` at `15,013`):** -/
  theorem odd_species_root_and_closed_sqsq_identities {X : ℕ} (hX : 3 ≤ X) :
      piOddExec X ≤ wheel6OddPrimeCap X ∧
      oddSpeciesPrefixCount .P_A X = piOddExec X ∧
      oddSpeciesPrefixCount .SQ_A X = piOddExec (GPFownershipRules.irootExec X 2) ∧
      oddSpeciesPrefixCount .C_A X = piOddExec (GPFownershipRules.irootExec X 3) ∧
      oddSpeciesPrefixCount .SQ_A_C_A X = piOddExec (GPFownershipRules.irootExec X 5) ∧
      oddSpeciesPrefixCount .SQ_A X + oddSpeciesPrefixCount .SQ_B X + oddSpeciesPrefixCount .SQ_SQ X =
        (Topologies.Domains.NaturalNumbers.isqrtExec X - 1) / 2
  /-- **Page 14 §3 & `2026-10-11` §7.2: Disjoint GPF-Stage `PureP(2)` Sum & Cutoff-Bounded Semiprime Count `|S(H, K)|`:** -/
  theorem odd_pureP2_disjoint_gpf_sum (X : ℕ) :
      (((Finset.Icc 3 X).filter (fun n => n % 2 = 1 ∧ ExactSpecies.RSC_canonicalDefinitions.IsPurePk 2 n)).card) =
        ∑ p₁ ∈ (Finset.Icc 3 (Topologies.Domains.NaturalNumbers.isqrtExec X)).filter Nat.Prime,
          (piOddExec (X / p₁) - piOddExec p₁)
  theorem cutoff_bounded_semiprime_and_lpf_rail_counts {H K p : ℕ}
      (hH : 2 ≤ H) (hp : Nat.Prime p) :
      let piAll := fun y => ((Finset.Icc 2 y).filter Nat.Prime).card
      let A_HK := ((Finset.Icc (K + 1) (Topologies.Domains.NaturalNumbers.isqrtExec H)).filter Nat.Prime)
      let P_lt_p := ((Finset.Ico 2 p).filter Nat.Prime).prod id
      (((Finset.Icc 2 H).filter (fun n =>
          Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2 ∧ K < n.minFac)).card) =
        (∑ a ∈ A_HK, (piAll (H / a) - piAll a + 1)) ∧
      (((Finset.Icc 2 H).filter (fun n => LPFownershipRules.lpfOf n = p)).card) =
        (if p ≤ H then 1 else 0) +
        ((Finset.Icc p (H / p)).filter (fun m => Nat.Coprime m P_lt_p)).card
  /-- **`CR-COM-001`–`002` & `2026-10-11` §4.2 Fixed-GPF Squarefree Total (`2^m`, `P-B = 2^m - 1`) & Squarelike Orientation Count (`2(n - 1)`):** -/
  theorem gpf_shell_squarefree_and_depth_three_identities {n m : ℕ} (hn1 : 1 ≤ n) :
      (∑ k ∈ Finset.Icc 1 (m + 1), Nat.choose m (k - 1)) = 2 ^ m ∧
      (∑ k ∈ Finset.Icc 2 (m + 1), Nat.choose m (k - 1)) = 2 ^ m - 1 ∧
      gpfSignatureMultinomialCount (n - 1) 2 [1, 1] = 2 * (n - 1) ∧
      gpfDepthAllCount n 4 = Nat.choose (n + 2) 3
  /-- **`BC02R` & `BC17` Exact Fixed-GPF `(k, t)`, Joint `(LPF, GPF, k, t)` & Multiset Pattern Counts (`PrimeEX` §9, `Native Prime Generation` §12):**
      1. Fixed-GPF `(g, k, t)` (`Nat.Prime g`, `1 ≤ k ≤ t`, `m_lt = π(g) - 1`):
         `#{n ≤ g^t | gpfOf n = g ∧ smallOmega n = k ∧ bigOmega n = t} = C(m_lt, k - 1) * C(t - 1, k - 1)`,
      2. **`BC02R` Joint `(ℓ, g, k, t)` (`ℓ < g` primes, `2 ≤ k ≤ t`):**
         `#{n ≤ g^t | lpfOf n = ℓ ∧ gpfOf n = g ∧ smallOmega n = k ∧ bigOmega n = t} = jointLPFGPFSupportDepthCount ℓ g k t`,
      3. **`BC17` Pattern Count (`ℓ = 3, g = 11, [1, 1, 3] ↦ 6`):** for any positive exponent list `pat` (`2 ≤ pat.length`)
         with distinct-value frequency list `mults = (Multiset.ofList pat).dedup.map (fun e => (Multiset.ofList pat).count e).toList`,
         `#{n ≤ g^(pat.sum) | lpfOf n = ℓ ∧ gpfOf n = g ∧ Multiset.ofList ((lpfExactSignature n).map (·.exp)) = Multiset.ofList pat} = jointLPFGPFPatternCount ℓ g pat.length mults`. -/
  theorem joint_lpf_gpf_support_depth_and_pattern_counts
      {ℓ g k k_g t : ℕ} (pat mults : List ℕ)
      (hℓ : Nat.Prime ℓ) (hg : Nat.Prime g) (hℓg : ℓ < g)
      (hk_g : 1 ≤ k_g ∧ k_g ≤ t) (hk : 2 ≤ k ∧ k ≤ t)
      (hpat_len : 2 ≤ pat.length) (hpat_pos : ∀ e ∈ pat, 1 ≤ e)
      (hmults_sum : mults.sum = pat.length)
      (hmults_freq : Multiset.ofList mults =
        (Multiset.ofList pat).dedup.map (fun e => (Multiset.ofList pat).count e)) :
      let m_lt := ((Finset.Ico 2 g).filter Nat.Prime).card
      (((Finset.Icc 2 (g ^ t)).filter (fun n =>
          GPFownershipRules.gpfOf n = g ∧
          Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n = k_g ∧
          Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = t)).card) =
        Nat.choose m_lt (k_g - 1) * Nat.choose (t - 1) (k_g - 1) ∧
      (((Finset.Icc 2 (g ^ t)).filter (fun n =>
          LPFownershipRules.lpfOf n = ℓ ∧
          GPFownershipRules.gpfOf n = g ∧
          Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n = k ∧
          Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = t)).card) =
        jointLPFGPFSupportDepthCount ℓ g k t ∧
      (((Finset.Icc 2 (g ^ pat.sum)).filter (fun n =>
          LPFownershipRules.lpfOf n = ℓ ∧
          GPFownershipRules.gpfOf n = g ∧
          Multiset.ofList ((LPFownershipRules.lpfSignature n).map Prod.snd) =
            Multiset.ofList pat)).card) =
        jointLPFGPFPatternCount ℓ g pat.length mults ∧
      jointLPFGPFPatternCount 3 11 3 [2, 1] = 6
  /-- **Page 5 Exact Odd-Rail Strike Formula (`H_m^{odd}(A, B)` without `ℤ` underflow):** -/
  theorem oddRailStrikeCount_eq_card_odd_multiples {m A B : ℕ}
      (hm_odd : m % 2 = 1) (hm1 : 1 ≤ m) (hA1 : 1 ≤ A) (hAB : A ≤ B) :
      oddRailStrikeCount m A B =
        ((Finset.Icc A B).filter (fun x => x % 2 = 1 ∧ m ∣ x)).card
  ```

---

## `#073` — `LimitsAndBounds.PrimeProgressionPnPlusOneRules`
- **Live Module:** [PrimeProgressionPnPlusOneRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeProgressionPnPlusOneRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **100% Pure-`ℕ` Kummer / Central-Binomial Bertrand Proof (`Step254a` / `Step255a` pattern, `0` `Mathlib.NumberTheory.Bertrand` / `ℝ` / Calculus imports per `LAW-4`!)** + odd-prime step $p_n + 2 \le p_{n+1}$ (`Step243.odd_prime_step_ge_two`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import PrimePulseGenerator.PrimeKnowledgeRules
  public import FlickerWaveform.ExactFlicker
  public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeProgressionPnPlusOneRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Bounded consecutive-prime progression witness `p_curr < p_next ≤ 2 * p_curr` (`p_next < 2 * p_curr` for `p_curr ≥ 2`). -/
  structure BoundedNextPrimeClamp where
    anchor : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor
    h_bertrand : anchor.p_next < 2 * anchor.p_curr
  ```
- **Exported Theorems:**
  ```lean
  theorem odd_prime_step_ge_two {p q : ℕ}
      (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 ≤ p) (hlt : p < q) :
      p + 2 ≤ q
  /-- **Pure-`ℕ` Kummer Valuation Cap & Bertrand Witness (`R13`, reused downstream by Stage 8 `#102` with `0` `ℝ` imports):** -/
  theorem kummer_centralBinomial_bertrand_witness {n q : ℕ} (hn1 : 1 ≤ n) :
      (Nat.Prime q →
        q ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (Nat.choose (2 * n) n) q) ≤ 2 * n) ∧
      ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n
  theorem exists_boundedNextPrimeClamp {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
      ∃ C : BoundedNextPrimeClamp, C.anchor.p_curr = p
  /-- `Step240`: Universal square-onset primality & next-prime connection (`n < B^2` clearing primes `< B` certifies `n ∈ UnifiedPrimeCarrier` and `Ω(n) = 1`). -/
  theorem generalized_square_onset_primality_and_omega_one {n B : ℕ}
      (hn2 : 2 ≤ n) (h_sq : n < B ^ 2)
      (h_clear : ∀ p : ℕ, Nat.Prime p → p < B → ¬ (p ∣ n)) :
      n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 1
  ```

---

## `#074` — `LimitsAndBounds.PrimorialProgressionPnPlusOneRules`
- **Live Module:** [PrimorialProgressionPnPlusOneRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimorialProgressionPnPlusOneRules.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Primorial vs. square-onset dominance $p_{n+1}^2 < P_n\#$ for $n \ge 4$ (`P_4# = 210 > 11^2 = 121`) + `Step240` `< W * p` coset-slice single-hit law + `Step22` `high_primorial_pn1_corrected_continuance` + **Unified 5-Field `PnPlusOneContinuanceCertificate`**.
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.PrimeProgressionPnPlusOneRules
  public import LimitsAndBounds.LocalModularRestrictions
  public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimorialProgressionPnPlusOneRules

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- **Unified 5-Field `P_{n+1}` Stage Continuance Certificate (`P_n+1` Consolidated Synthesis):**
      Connects all five `P_{n+1}` continuance levels to a single typed arithmetic event:
      1. `fullPrefixSlot` (`u = c * W + a < A`, `Nat.Coprime u W`),
      2. `nextPrimeStrikePhase` (`ρ_q(u) = (-u * A^{-1}) mod q`),
      3. `properLPFOwner` (`q < m ∧ q ∣ m → lpfOf m = q`),
      4. `gapCoalescenceEnergyDelta` (`2 * d_a * d_b` local merge gain conserving span `q * W_n`),
      5. `signedWitnessTurnoverBalance` (`c_{M+1} + L_M = c_M + G_M + diagEntry`). -/
  structure PnPlusOneContinuanceCertificate (A W q : ℕ) where
    fullPrefixSlot : ℕ
    nextPrimeStrikePhase : ℕ
    properLPFOwner : ℕ
    gapCoalescenceEnergyDelta : ℤ
    witnessCurr : ℕ
    witnessNext : ℕ
    witnessLoss : ℕ
    witnessGain : ℕ
    diagEntry : ℕ
    h_slot_safe : fullPrefixSlot < A ∧ Nat.Coprime fullPrefixSlot W
    h_phase_lt : nextPrimeStrikePhase < q
    h_owner_eq_q : properLPFOwner = q
    h_turnover : witnessNext + witnessLoss = witnessCurr + witnessGain + diagEntry
  ```
- **Exported Theorems:**
  ```lean
  theorem primorial_gt_nextPrime_sq_propagation
      {W_n p_curr p_next p_after : ℕ}
      (h_base : (p_next * p_next) < W_n)
      (hp_next : 5 ≤ p_next)
      (h_bertrand : p_after < 2 * p_next) :
      (p_after * p_after) < p_next * W_n
  /-- `Step240`: On any single-coset slice `S ⊆ [0, 2M]` modulo `W` of span `< W * p` (`Nat.Coprime W p`), `p` strikes `2 * M - a` at most once! -/
  theorem coset_slice_coprime_step_single_hit
      {M W p : ℕ} (S : Finset ℕ) (h_cop : Nat.Coprime W p)
      (h_le_2M : ∀ a ∈ S, a ≤ 2 * M)
      (h_same_coset : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ % W = a₂ % W)
      (h_span : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≤ a₂ → a₂ - a₁ < W * p) :
      ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ < a₂ → ¬ (p ∣ (2 * M - a₁) ∧ p ∣ (2 * M - a₂))
  /-- **`P_n+1` Part II Version 6 (`Step22.high_primorial_pn1_corrected_continuance`):**
      Across `[0, q * W_n)`, `ω_q ∈ {1, 2}` yields `S_n ≤ (q - ω_q) * S_n` (strict `S_n < (q - ω_q) * S_n` for `q ≥ 5`),
      and any individual segment with `B_X + O_X < S_n` retains `0 < S_n - (B_X + O_X)` unobstructed witnesses! -/
  theorem high_primorial_pn1_corrected_continuance
      {S_n q ω_q B_X O_X : ℕ}
      (hS : 0 < S_n) (hq3 : 3 ≤ q) (hω : ω_q = 1 ∨ ω_q = 2)
      (h_seg_budget : B_X + O_X < S_n) :
      S_n ≤ (q - ω_q) * S_n ∧ (5 ≤ q → S_n < (q - ω_q) * S_n) ∧ 0 < S_n - (B_X + O_X)
  theorem pnPlusOneContinuanceCertificate_witnessNext_pos {A W q : ℕ}
      (C : PnPlusOneContinuanceCertificate A W q)
      (h_margin : C.witnessLoss < C.witnessCurr + C.witnessGain + C.diagEntry) :
      1 ≤ C.witnessNext
  ```

---

## Master Shield & Anti-Shield Polarity, Protection & Coverage Matrix (`#075`–`#077`)

Across the historical corpus (`UnitModularTargetShield`, Track A `2026-10-23`, September `H/D/C` Anti-Shield, `Step22/23`, `Step40`, `Step66`–`Step69`, and Track BC `V56/V58/V59/V68`), "Shield" and "Anti-Shield" have been used in **both** witness-preserving and countercase-blocking directions. The `Shield_AntiShield/` suite disambiguates all seven concepts cleanly while enforcing `GUARD-44` (`QRCoordinate` / Prefix-Wave-Shear) and `GUARD-38` (universal symbolic theorems, zero empirical finite witness tables):

| Concept & Historical Polarity | Exact Mathematical Meaning | Canonical Module |
|---|---|---|
| **1. Protective Shield** *(Witness-preserving)* | Target-divisor exclusion: for upper prime $g \in (M, 2M)$, $\gcd(2M, 2M - g) = 1$, so $\mathrm{LPF}(2M - g) \nmid 2M$ (`targetShield_collision_forces_self`). | `#075` |
| **2. Complete Shield Certificate** *(Pointwise primality)* | Excludes all possible owners $\le \lfloor\sqrt{\cdot}\rfloor$: Condition A ($Z_U(L)=Z_U(U)=1$), Condition B ($E - p < (P+1)^2$), Condition C ($2M - g < r(2M)^2$, protected tail $T_M$, whole-source $M < r(2M)^2 \iff T_E = \varnothing$), Remaining-Owner $\mathcal{Q}(2M, x)$, & universal TDM prefix horizon $B_{\max}(m) = 2m(m+1)-1$. | `#075` |
| **3. Quotient-One Rules (`R01`–`R12`) & Active Alphabet $T_E$** | `qrEncode (2M) ℓ = (1, 2M - ℓ)`, slope-`-1` gap reflection, mirrored $\gcd(L,U)=\gcd(M,r)$, arbitrary-modulus $d \mid 2M \iff d/\gcd(d,2) \mid M$, & $G_{\mathrm{distinct}} = |Q_E| - |\bigcup_{q \in T_E} B_q|$. | `#075` |
| **4. Local / Primorial / Geometric Anti-Shield** *(Escape from strikes)* | $\mathcal{A}_q(M) = \{c < q \mid c \not\equiv \pm M \pmod q\}$ ($q-1$ vs. $q-2$), Wave rays `qrDecode P_N (k, a)` + square-barrier $(N+1)^2$, diameter noncollision (`b - a < 2q`, generalizing $A_8$), 4-way triangle nonresonance ($H \equiv E^2 \pmod t \iff t \mid s$), & two-sided factorial bracket $C = k! + (x-p) = (k+1)! - (y+p)$. | `#075` |
| **5. Perfect Anti-Shield Coverage (`V58/V59`)** *(All-blocked countercase)* | `v58PerfectAntiShield M ↔ v58RawCoveredRays M = Φ_M ↔ v56AllBlocked M ↔ ∀ r ∈ Φ_M, Ω(M^2 - r^2) ≥ 3` (forces `¬ Prime M`), computable `(Bool × ℕ)` owner partition, & V59 redundancy conservation $|\mathcal{I}_M| + |G_M| = |\Phi_M| + X_M$. | `#076` |
| **6. Capacity Shield & 6-Method Anti-Shield Refutation** | September $H \subseteq C \subseteq H \cup D$ ($B_1 < |H|$), V68 Compensated Shield $G + B = S + J + X$ ($B_{\max} < S_{\min} + J_{\min}$), Bilateral Overlap $|F| + |B_L| + |B_U| = |A_z| + |B_L \cap B_U|$ ($U_L + U_U < |A_z| + I_{\min}$), & Track B ray-to-slot capacity `AntiShieldRefutationCertificate`. | `#076` |
| **7. Three-Prime Horizon $H_3(M)$ & 10-Route Shield Portfolio** | Catalog onsets $(s_1, s_2, s_3) = (q_0^2 - M, q_0 q_1 - M, H_3(M) - M)$, positive prefix surplus, ESR6 signed midpoint transport, & `TenRouteShieldCertificate` (`master_ten_route_shield_guarantees_goldbach`). | `#077` |

---

## `#075` — `LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence`
- **Live Module:** [BilateralShieldCoalescence.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/BilateralShieldCoalescence.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** **Guarded $q_E^2$ Upper-Prime Shield** from [Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean) (`GUARD-29`, `0` `omega`!) + **`P_n+1` Part II Version 16 Adaptive Shield Bridge** + **Protective & Complete Shield Rules (`UnitModularTargetShield`, `2026-10-23` First-Missing-Prime $r(2M)$, Remaining-Owner $\mathcal{Q}(E, x)$, Universal TDM Prefix Horizon $B_{\max} = 2m(m+1)-1$), 12 Quotient-One Modulo Rules (`R01`–`R12`) & Active Obstruction Alphabet $T_E$, and Local / Primorial-Ray / Diameter / 4-Way Triangle / Factorial-Bracket Anti-Shield Laws** (`2026-10-28` Shield & Anti-Shield syntheses; `Step22/23`, `Step40`, `Step66`, `Step68`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.LPFownershipRules
  public import LimitsAndBounds.LocalModularRestrictions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence

  @[expose] public section
  ```
- **Exported Definitions & Types (Protective/Complete Shield, Active Alphabet $T_E$, & `QRCoordinate` Anti-Shield Rays):**
  ```lean
  open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMax isqrtExec)

  /-- Least odd prime non-divisor `q_E ≥ 3` of `2 * M` (`q_E ∤ 2 * M` and every odd prime `3 ≤ ℓ < q_E` divides `M`). -/
  def IsFirstNonDivisorPrime (M q_E : ℕ) : Prop :=
    Nat.Prime q_E ∧ 3 ≤ q_E ∧ ¬ (q_E ∣ M) ∧
    ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q_E → ℓ ∣ M

  /-- **Guarded $q_E^2$ Upper-Prime Shield Zone (`Step253a` / `GUARD-29`):**
      Requires BOTH `M < g` AND `2 * M - q_E ^ 2 < g` (`natMax M (2 * M - q_E ^ 2) < g ∧ g ≤ 2 * M - 3`). -/
  def InGuardedUpperShieldZone (M q_E g : ℕ) : Prop :=
    natMax M (2 * M - q_E ^ 2) < g ∧ g ≤ 2 * M - 3

  /-- **Canonical First-Missing-Prime `r(E) = min {q prime | q ∤ E}` (`2026-10-23` Track A / Condition C):** -/
  def IsFirstMissingPrime (E r_E : ℕ) : Prop :=
    Nat.Prime r_E ∧ ¬ (r_E ∣ E) ∧ ∀ q : ℕ, q < r_E → Nat.Prime q → q ∣ E

  /-- **Quotient-One Upper-Prime Source Carrier `Q_E(M)`, Winners, Protected Tail `T_M` & Remaining/Active Owner Alphabets:** -/
  def upperPrimeCandidates (M : ℕ) : Finset ℕ :=
    (Finset.Icc (M + 1) (2 * M - 3)).filter Nat.Prime

  def upperPrimeGoldbachWinners (M : ℕ) : Finset ℕ :=
    (upperPrimeCandidates M).filter (fun g => Nat.Prime (2 * M - g))

  def shieldProtectedTail (M r_E : ℕ) : Finset ℕ :=
    (upperPrimeCandidates M).filter (fun g => 2 * M - g < r_E * r_E)

  def remainingOwnerAlphabet (E x : ℕ) : Finset ℕ :=
    ((Finset.Icc 2 (isqrtExec x)).filter Nat.Prime).filter (fun q => ¬ (q ∣ E))

  def activeObstructionAlphabet (M : ℕ) : Finset ℕ :=
    ((Finset.Icc 3 (isqrtExec (M - 1))).filter Nat.Prime).filter (fun q => ¬ (q ∣ 2 * M))

  def clippedBadUpperClass (M q : ℕ) : Finset ℕ :=
    (upperPrimeCandidates M).filter (fun g =>
      (Topologies.ModularTopologies.qrEncode (2 * M - g) q).2 = 0 ∧ g + q * q ≤ 2 * M)

  /-- **Local Raw Shield `S_q(M)`, Local Anti-Shield `A_q(M)` & Primorial `QRCoordinate` Ray (`GUARD-44`):** -/
  def localRawShieldResidues (M q : ℕ) : Finset ℕ :=
    (Finset.range q).filter (fun c =>
      c = (Topologies.ModularTopologies.qrEncode M q).2 ∨
      c = (q - (Topologies.ModularTopologies.qrEncode M q).2) % q)

  def localRawAntiShieldResidues (M q : ℕ) : Finset ℕ :=
    (Finset.range q) \ localRawShieldResidues M q

  def antiShieldRayPoint (P_N k a : ℕ) : ℕ :=
    Topologies.ModularTopologies.qrDecode P_N (k, a)
  ```
- **Exported Theorems:**
  ```lean
  theorem guarded_upper_shield_prime_yields_goldbach_pair
      {M q_E g : ℕ}
      (hqE : IsFirstNonDivisorPrime M q_E)
      (hg_zone : InGuardedUpperShieldZone M q_E g)
      (hg_prime : Nat.Prime g) :
      Nat.Prime (2 * M - g) ∧ (2 * M - g) + g = 2 * M
  /-- **`P_n+1` Part II Version 16 (Adaptive First-Unshielded-Prime `q_E` vs. Fixed-Stage `P_{n+1}` Coincidence):**
      For `2 ≤ p_n` and `q = P_{n+1}`, the target-adaptive first missing prime `q_E` coincides with `P_{n+1}`
      IF AND ONLY IF `primorialUpTo p_n ∣ (2 * M)` and `¬ (q ∣ M)`! -/
  theorem adaptive_firstNonDivisorPrime_iff_pnPlusOne
      {M p_n q : ℕ} (hp2 : 2 ≤ p_n)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff p_n q) :
      IsFirstNonDivisorPrime M q ↔
        (PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo p_n ∣ 2 * M ∧ ¬ (q ∣ M))
  /-- **`Step253a.qE_shield_auto_promotion` (`ResearchConvoBisections.pdf` p. 73):**
      Whenever `W_s ∣ 2 * M` (e.g. `2M = P_7# = 510,510` at `M = 255,255`), ANY lower prime `L = M - r` (`r < M`)
      not dividing `W_s` (`∀ p : ℕ, Nat.Prime p → p ∣ W_s → p < M - r`) satisfies BOTH `Nat.Coprime (M - r) W_s`
      AND `Nat.Coprime (M + r) W_s` automatically with **zero** upper-lane loss! -/
  theorem qE_shield_auto_promotion
      {W_s M r : ℕ} (hr : r < M) (hW_dvd : W_s ∣ 2 * M)
      (hp_low : Nat.Prime (M - r))
      (h_above : ∀ p : ℕ, Nat.Prime p → p ∣ W_s → p < M - r) :
      Nat.Coprime (M - r) W_s ∧ Nat.Coprime (M + r) W_s
  /-- **`S02.15` (`UnitModularTargetShield.targetShield_prime_complement_below_square`, `2026-10-23` §6):**
      Local constructive target-shield prime-complement certificate at arbitrary `(E, P, p)`:
      if `Nat.Prime p`, `P < p ≤ E`, `2 ≤ E - p`, every prime `r ≤ P` divides `E`, and `E - p < (P + 1) ^ 2`,
      then `LPFownershipRules.lpfOf (E - p) > P` and **`Nat.Prime (E - p)` holds unconditionally**
      (e.g. `E = 30, P = 3, p = 19 ⟹ E - p = 11 < 16` prime)! -/
  theorem targetShield_prime_complement_below_square
      {E P p : ℕ} (hp : Nat.Prime p) (hP_lt : P < p) (hp_le : p ≤ E) (h_diff : 2 ≤ E - p)
      (h_shield : ∀ r : ℕ, Nat.Prime r → r ≤ P → r ∣ E)
      (h_sq : E - p < (P + 1) ^ 2) :
      P < LPFownershipRules.lpfOf (E - p) ∧ Nat.Prime (E - p)
  /-- **Protective Shield, First-Missing-Prime Complete Shield, Remaining-Owner Equivalence & Universal Prefix Horizon (`Conditions A–C, E`):**
      1. **`targetShield_collision_forces_self` & Exclusion:** for prime `g ≤ E` and prime `q`, `(q ∣ E → q ∣ (E - g) → q = g)` and `(q ∣ E → q ≠ g → ¬ (q ∣ (E - g)))`,
      2. **Protective Coprimality (`M < g < 2M - 1` prime):** `Nat.Coprime (2 * M) (2 * M - g) ∧ Nat.Coprime M (2 * M - g) ∧ ¬ (LPFownershipRules.lpfOf (2 * M - g) ∣ 2 * M)`,
      3. **First-Missing-Prime Weld (`1 ≤ M`):** `IsFirstMissingPrime (2 * M) r_E ↔ IsFirstNonDivisorPrime M r_E`,
      4. **Protected Tail `T_M` & Whole-Source Equivalence (`M < r_E^2 ↔ T_E = ∅`, characterizing the 15 whole-source midpoints without hardcoded tables):**
         every `g ∈ shieldProtectedTail M r_E` has `Nat.Prime (2 * M - g) ∧ LPFownershipRules.lpfCofactor (2 * M - g) = 1`,
         `shieldProtectedTail M r_E ⊆ upperPrimeGoldbachWinners M`, and `activeObstructionAlphabet M = ∅ ↔ M < r_E * r_E`
         (`M < r_E * r_E → upperPrimeGoldbachWinners M = upperPrimeCandidates M`, e.g. `E = 60, r(60) = 7`),
      5. **General Remaining-Owner Complete Shield (`E = 98, g = 79 ↦ 19`):** for prime `g` (`M < g`, `g + 2 ≤ 2 * M`),
         `Nat.Prime (2 * M - g) ↔ ∀ q ∈ remainingOwnerAlphabet (2 * M) (2 * M - g), ¬ (q ∣ (2 * M - g))`,
      6. **Condition A (`Z_U = 1` Two-Sided Clearance, `1 ≤ R`, `R + 3 ≤ M`):**
         `((∀ p ≤ isqrtExec (M - R), Nat.Prime p → ¬ (p ∣ (M - R))) ∧ (∀ q ≤ isqrtExec (M + R), Nat.Prime q → ¬ (q ∣ (M + R)))) ↔ (LPFownershipRules.lpfCofactor (M - R) = 1 ∧ LPFownershipRules.lpfCofactor (M + R) = 1)`,
      7. **Condition E Universal TDM Square-Onset Prefix Horizon (`1 ≤ m`, `r_odd = 2 * m + 1`, `B_max = 2 * m * (m + 1) - 1`):**
         `2 * B_max + 1 + 2 = r_odd ^ 2 ∧ (B ≤ B_max → 2 * B + 1 < r_odd ^ 2) ∧ 2 * (B_max + 1) + 1 = r_odd ^ 2`
         (recovering `B ≤ 3, 11, 23, 59, 83, 143, 179` for `r_E = 3, 5, 7, 11, 13, 17, 19`)! -/
  theorem protective_and_complete_shield_laws
      {E M g q r_E R m B : ℕ} (hM1 : 1 ≤ M) (hm1 : 1 ≤ m) :
      let r_odd := 2 * m + 1
      let B_max := 2 * m * (m + 1) - 1
      (g ≤ E → Nat.Prime g → Nat.Prime q →
        (q ∣ E → q ∣ (E - g) → q = g) ∧ (q ∣ E → q ≠ g → ¬ (q ∣ (E - g)))) ∧
      (M < g → g + 1 < 2 * M → Nat.Prime g →
        Nat.Coprime (2 * M) (2 * M - g) ∧ Nat.Coprime M (2 * M - g) ∧
        ¬ (LPFownershipRules.lpfOf (2 * M - g) ∣ 2 * M)) ∧
      (IsFirstMissingPrime (2 * M) r_E ↔ IsFirstNonDivisorPrime M r_E) ∧
      (IsFirstMissingPrime (2 * M) r_E →
        (∀ u ∈ shieldProtectedTail M r_E,
          Nat.Prime (2 * M - u) ∧ LPFownershipRules.lpfCofactor (2 * M - u) = 1) ∧
        shieldProtectedTail M r_E ⊆ upperPrimeGoldbachWinners M ∧
        (activeObstructionAlphabet M = ∅ ↔ M < r_E * r_E) ∧
        (M < r_E * r_E → upperPrimeGoldbachWinners M = upperPrimeCandidates M)) ∧
      (M < g → g + 2 ≤ 2 * M → Nat.Prime g →
        (Nat.Prime (2 * M - g) ↔
          ∀ q_rem ∈ remainingOwnerAlphabet (2 * M) (2 * M - g), ¬ (q_rem ∣ (2 * M - g)))) ∧
      (1 ≤ R → R + 3 ≤ M →
        (((∀ p ≤ isqrtExec (M - R), Nat.Prime p → ¬ (p ∣ (M - R))) ∧
          (∀ q_u ≤ isqrtExec (M + R), Nat.Prime q_u → ¬ (q_u ∣ (M + R)))) ↔
          (LPFownershipRules.lpfCofactor (M - R) = 1 ∧
           LPFownershipRules.lpfCofactor (M + R) = 1))) ∧
      2 * B_max + 1 + 2 = r_odd ^ 2 ∧
      (B ≤ B_max → 2 * B + 1 < r_odd ^ 2) ∧
      2 * (B_max + 1) + 1 = r_odd ^ 2
  /-- **Twelve Quotient-One Modulo Rules (`R01`–`R12`) & Active Obstruction Alphabet Coverage (`Step40`, `Anti-Shield Review` §7):**
      1. **`R01` & `R12`:** for `M < ℓ₁ ≤ ℓ₂ < 2 * M`, `qrEncode (2 * M) ℓ₁ = (1, 2 * M - ℓ₁)` and `(qrEncode (2 * M) ℓ₁).2 - (qrEncode (2 * M) ℓ₂).2 = ℓ₂ - ℓ₁`,
      2. **`R03`, `R07`, `R08`, `R09`:** for `r ≤ M` with `(M - r) % 2 = 1`, `Nat.gcd (M - r) (M + r) = Nat.gcd M r ∧ Nat.gcd (2 * M) (M - r) = Nat.gcd M r`;
         for `1 ≤ d`, `d ∣ 2 * M ↔ (d / Nat.gcd d 2) ∣ M`; for `1 ≤ a`, `(qrEncode (M - r) (q ^ a)).2 = 0 ↔ r % (q ^ a) = M % (q ^ a)`,
      3. **Exact Quotient-One Active-Alphabet Conservation:**
         `(upperPrimeGoldbachWinners M).card + ((activeObstructionAlphabet M).biUnion (clippedBadUpperClass M)).card = (upperPrimeCandidates M).card`! -/
  theorem quotientOne_twelve_rules_and_active_alphabet_coverage
      {M ℓ₁ ℓ₂ r d q a : ℕ} (hℓ : M < ℓ₁ ∧ ℓ₁ ≤ ℓ₂ ∧ ℓ₂ < 2 * M)
      (hr : r ≤ M) (hodd : (M - r) % 2 = 1) (hd1 : 1 ≤ d) (ha1 : 1 ≤ a) :
      Topologies.ModularTopologies.qrEncode (2 * M) ℓ₁ = (1, 2 * M - ℓ₁) ∧
      (Topologies.ModularTopologies.qrEncode (2 * M) ℓ₁).2 -
        (Topologies.ModularTopologies.qrEncode (2 * M) ℓ₂).2 = ℓ₂ - ℓ₁ ∧
      Nat.gcd (M - r) (M + r) = Nat.gcd M r ∧
      Nat.gcd (2 * M) (M - r) = Nat.gcd M r ∧
      (d ∣ 2 * M ↔ (d / Nat.gcd d 2) ∣ M) ∧
      ((Topologies.ModularTopologies.qrEncode (M - r) (q ^ a)).2 = 0 ↔
        r % (q ^ a) = M % (q ^ a)) ∧
      (upperPrimeGoldbachWinners M).card +
        ((activeObstructionAlphabet M).biUnion (clippedBadUpperClass M)).card =
        (upperPrimeCandidates M).card
  /-- **Local Anti-Shield `q-1/q-2` Counts, `QRCoordinate` Rays, Diameter Noncollision, 4-Way Triangle Nonresonance & Factorial Brackets (`Rules AS1, AS3–AS6`):**
      1. **Local `q - 1` vs. `q - 2` Partition (`Nat.Prime q`, `q ≠ 2`):** `Disjoint (localRawShieldResidues M q) (localRawAntiShieldResidues M q)`,
         `card + card = q`, `(q ∣ M → card = q - 1)`, and `(¬ (q ∣ M) → card = q - 2)`,
      2. **Primorial `QRCoordinate` Ray & Square-Barrier Alternative (`r ∈ midpointOddRadiusFinset M`, `3 ≤ M`):**
         `(q ∣ P_N → (qrEncode (antiShieldRayPoint P_N k a_slot) q).2 = a_slot % q)` and when `M - r, M + r` avoid proper prime divisors `≤ N`,
         `(M - r < (N + 1) ^ 2 ∧ M + r < (N + 1) ^ 2 → Nat.Prime (M - r) ∧ Nat.Prime (M + r))`,
      3. **Universal Diameter-Bounded Leg Noncollision (`Step22/23`, specializing to `A_8 = {3,5,7,11,13,17,19,23}` with diameter `20 < 2·11`):**
         for any odd leg set `A_legs` (`a % 2 = 1 ∧ 2 ≤ E - a ∧ a ≤ E`) and odd `q` with `b - a < 2 * q` across `A_legs`,
         `((A_legs.filter (fun a => (qrEncode (E - a) q).2 = 0)).card) ≤ 1`, and for any odd owner pool `Owners` covering composite `lpfOf (E - a)` with `b - a < 2 * q'`,
         `A_legs.card - Owners.card ≤ (A_legs.filter (fun a => Nat.Prime (E - a))).card`,
      4. **4-Way Geometric Triangle Nonresonance (`0 < r < M`, `Nat.Prime (M + r)`, odd prime `t < M + r`, `H = (M + r)^2 + (M - r)^2`):**
         `¬ (t ∣ (M - r))` is mutually equivalent to `(qrEncode (M + r) t).2 ≠ (qrEncode (2 * M) t).2`,
         `(qrEncode r t).2 ≠ (qrEncode M t).2`, and `(qrEncode H t).2 ≠ (qrEncode ((2 * M) ^ 2) t).2`,
      5. **Two-Sided Factorial-Bracket Anti-Shield (`k! ≤ A ≤ (k + 1)!`, `p ≤ A - k!`, `1 ≤ q_f ≤ k`):**
         `A - p = k! + ((A - k!) - p) = (k + 1)! - (((k + 1)! - A) + p)` and `(q_f ∣ (A - p) ↔ q_f ∣ ((A - k!) - p))`! -/
  theorem local_antiShield_rays_diameter_triangle_and_factorial_bracket
      {M q P_N k a_slot N r E t k_fac A p_leg q_f : ℕ}
      (A_legs Owners : Finset ℕ) (hq : Nat.Prime q) (hq_odd : q ≠ 2) :
      let fk := PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec k_fac
      let fk1 := PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec (k_fac + 1)
      Disjoint (localRawShieldResidues M q) (localRawAntiShieldResidues M q) ∧
      (localRawShieldResidues M q).card + (localRawAntiShieldResidues M q).card = q ∧
      (q ∣ M → (localRawAntiShieldResidues M q).card = q - 1) ∧
      (¬ (q ∣ M) → (localRawAntiShieldResidues M q).card = q - 2) ∧
      (q ∣ P_N →
        (Topologies.ModularTopologies.qrEncode (antiShieldRayPoint P_N k a_slot) q).2 = a_slot % q) ∧
      (3 ≤ M → r ∈ LPFownershipRules.midpointOddRadiusFinset M →
        (∀ p_b ≤ N, Nat.Prime p_b →
          ¬ (p_b ∣ (M - r) ∧ p_b < M - r) ∧ ¬ (p_b ∣ (M + r) ∧ p_b < M + r)) →
        M - r < (N + 1) ^ 2 → M + r < (N + 1) ^ 2 →
        Nat.Prime (M - r) ∧ Nat.Prime (M + r)) ∧
      ((∀ a ∈ A_legs, a % 2 = 1 ∧ 2 ≤ E - a ∧ a ≤ E) →
        (∀ a ∈ A_legs, ∀ b ∈ A_legs, a < b → b - a < 2 * q) →
        ((A_legs.filter (fun a =>
          (Topologies.ModularTopologies.qrEncode (E - a) q).2 = 0)).card) ≤ 1) ∧
      ((∀ a ∈ A_legs, a % 2 = 1 ∧ 2 ≤ E - a ∧ a ≤ E) →
        (∀ a ∈ A_legs, ¬ Nat.Prime (E - a) → LPFownershipRules.lpfOf (E - a) ∈ Owners) →
        (∀ q' ∈ Owners, q' % 2 = 1 ∧ ∀ a ∈ A_legs, ∀ b ∈ A_legs, a < b → b - a < 2 * q') →
        A_legs.card - Owners.card ≤ (A_legs.filter (fun a => Nat.Prime (E - a))).card) ∧
      (0 < r → r < M → Nat.Prime (M + r) → Nat.Prime t → t ≠ 2 → t < M + r →
        let H := (M + r) ^ 2 + (M - r) ^ 2
        (¬ (t ∣ (M - r)) ↔
          (Topologies.ModularTopologies.qrEncode (M + r) t).2 ≠
            (Topologies.ModularTopologies.qrEncode (2 * M) t).2) ∧
        (¬ (t ∣ (M - r)) ↔
          (Topologies.ModularTopologies.qrEncode r t).2 ≠
            (Topologies.ModularTopologies.qrEncode M t).2) ∧
        (¬ (t ∣ (M - r)) ↔
          (Topologies.ModularTopologies.qrEncode H t).2 ≠
            (Topologies.ModularTopologies.qrEncode ((2 * M) ^ 2) t).2)) ∧
      (fk ≤ A → A ≤ fk1 → p_leg ≤ A - fk → 1 ≤ q_f → q_f ≤ k_fac →
        A - p_leg = fk + ((A - fk) - p_leg) ∧
        A - p_leg = fk1 - ((fk1 - A) + p_leg) ∧
        (q_f ∣ (A - p_leg) ↔ q_f ∣ ((A - fk) - p_leg)))
  ```

---

## `#076` — `LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover`
- **Live Module:** [AntiShieldCountercaseCover.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/AntiShieldCountercaseCover.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean) (`ResidualMidpoint`, `residualMidpoint_six_le`, Tier 1 `0` `omega`!) + **Track BC `V56/V58` Perfect Anti-Shield Coverage, Computable `(Bool × ℕ)` Canonical Blocked-Owner Partition, `V59C` Strike-Incidence & Redundancy Excess Conservation, Semiprime-Parabola $\Omega(M^2 - r^2) = 2$ Equivalence, September `H/D/C` First-Moment Envelope, `V68` Compensated Shield ($G + B = S + J + X$), Bilateral Base/Tail Overlap, & Master 6-Method `AntiShieldRefutationCertificate`** ([TrackBC_V58AntiShieldCoverage.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackBC/Capacity_and_Transfer/TrackBC_V58AntiShieldCoverage.lean), [TrackBC_V68ACompensatedShield.lean](file:///home/nothideokuze/NewMagik/FiberSpace/TrackBC/Capacity_and_Transfer/TrackBC_V68ACompensatedShield.lean), `Step68`, `Step69`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
  public import LimitsAndBounds.GPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

  @[expose] public section
  ```
- **Exported Definitions & Types (`V56/V58/V59` Coverage, `(Bool × ℕ)` Owner Fibers, `H/D/C` Envelope & 6-Method Refutation):**
  ```lean
  /-- Residual non-trivial Goldbach midpoint `M`: `4 ≤ M`, `M` is composite (`2M ≠ M + M` prime), and `2M - 3` is composite. -/
  def ResidualMidpoint (M : ℕ) : Prop :=
    4 ≤ M ∧ ¬ Nat.Prime M ∧ ¬ Nat.Prime (2 * M - 3)

  /-- Anti-Shield Countercase Hypothesis: every odd prime `p ∈ [3, M - 1]` has composite mirror `2 * M - p`. -/
  def AntiShieldCountercase (M : ℕ) : Prop :=
    ResidualMidpoint M ∧ ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p < M → ¬ Nat.Prime (2 * M - p)

  /-- **V58 `QRCoordinate` Proper Prime Strike & V56/V58 Coverage Objects (`Perfect Anti-Shield` §3, `GUARD-44`):**
      Uses `LPFownershipRules.midpointOddRadiusFinset M` (`= Φ_M`, exact card `(M - 1) / 2` for all `M ≥ 3`). -/
  def v58PrimeProperStrike (n q : ℕ) : Prop :=
    Nat.Prime q ∧ (Topologies.ModularTopologies.qrEncode n q).2 = 0 ∧ q < n

  def v58RayProperStrike (M r q : ℕ) : Prop :=
    v58PrimeProperStrike (M - r) q ∨ v58PrimeProperStrike (M + r) q

  noncomputable def v56BlockedOffsets (M : ℕ) : Finset ℕ :=
    (LPFownershipRules.midpointOddRadiusFinset M).filter
      (fun r => ¬ Nat.Prime (M - r) ∨ ¬ Nat.Prime (M + r))

  noncomputable def v56GoldbachWitnesses (M : ℕ) : Finset ℕ :=
    (LPFownershipRules.midpointOddRadiusFinset M).filter
      (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))

  def v56AllBlocked (M : ℕ) : Prop :=
    v56GoldbachWitnesses M = ∅

  noncomputable def v58ProperBlockedOffsets (M : ℕ) : Finset ℕ :=
    (LPFownershipRules.midpointOddRadiusFinset M).filter
      (fun r => ∃ q ∈ Finset.Icc 2 (2 * M), v58RayProperStrike M r q)

  noncomputable def v58RawAntiShieldIncidences (M : ℕ) : Finset (ℕ × ℕ) :=
    (LPFownershipRules.midpointOddRadiusFinset M ×ˢ Finset.Icc 2 (2 * M)).filter
      (fun rq => v58RayProperStrike M rq.1 rq.2)

  noncomputable def v58RawCoveredRays (M : ℕ) : Finset ℕ :=
    (v58RawAntiShieldIncidences M).image Prod.fst

  def v58PerfectAntiShield (M : ℕ) : Prop :=
    v58RawCoveredRays M = LPFownershipRules.midpointOddRadiusFinset M

  /-- **Computable V58 Canonical `(Bool × ℕ)` Blocked-Owner Key & Disjoint Owner Fiber (`Perfect Anti-Shield` §4):**
      Uses `lpfCofactor (M - r) != 1` (`0` `decide`!) to select `(false, lpfOf (M - r))` when `M - r` is composite,
      else `(true, lpfOf (M + r))`! -/
  def v58CanonicalOwnerKey (M r : ℕ) : Bool × ℕ :=
    if LPFownershipRules.lpfCofactor (M - r) != 1 then
      (false, LPFownershipRules.lpfOf (M - r))
    else
      (true, LPFownershipRules.lpfOf (M + r))

  noncomputable def v58OwnerFiber (M : ℕ) (key : Bool × ℕ) : Finset ℕ :=
    (v56BlockedOffsets M).filter (fun r => v58CanonicalOwnerKey M r = key)

  /-- **V59 Incidence Fiber `I_M(r)` & Redundancy Excess `X_M = ∑_{r ∈ B_M} (|I_M(r)| - 1)` (`Perfect Anti-Shield` §5):** -/
  noncomputable def v59IncidenceFiber (M r : ℕ) : Finset ℕ :=
    (Finset.Icc 2 (2 * M)).filter (fun q => v58RayProperStrike M r q)

  noncomputable def v59RedundancyExcess (M : ℕ) : ℕ :=
    ∑ r ∈ v58ProperBlockedOffsets M, ((v59IncidenceFiber M r).card - 1)

  /-- **September `H / D / C` Anti-Shield Envelope (`Anti-Shield Review` §5 & §11.2):** -/
  noncomputable def antiShieldRawSafeH {α : Type*} (P : Finset α) (Q : Finset ℕ)
      (rawHit : ℕ → α → Prop) : Finset α :=
    P.filter (fun r => ∀ q ∈ Q, ¬ rawHit q r)

  noncomputable def antiShieldProperSurvC {α : Type*} (P : Finset α) (Q : Finset ℕ)
      (properHit : ℕ → α → Prop) : Finset α :=
    P.filter (fun r => ∀ q ∈ Q, ¬ properHit q r)

  noncomputable def antiShieldRescueD {α : Type*} [DecidableEq α] (P : Finset α) (Q : Finset ℕ)
      (rawHit properHit : ℕ → α → Prop) : Finset α :=
    Q.biUnion (fun q => P.filter (fun r => rawHit q r ∧ ¬ properHit q r))

  /-- **Master 6-Method `AntiShieldRefutationCertificate M` (`Anti-Shield Detailed Review` §6 Table):** -/
  inductive AntiShieldRefutationCertificate (M : ℕ) : Prop where
    | directPhysicalCoverage (U_M : ℕ)
        (h_le : (v56BlockedOffsets M).card ≤ U_M)
        (h_lt : U_M < (LPFownershipRules.midpointOddRadiusFinset M).card)
    | firstMomentHDC (Q T : Finset ℕ) (L_tail : Finset ℕ)
        (rawHit properHit : ℕ → ℕ → Prop)
        (h_imp : ∀ q ∈ Q, ∀ r ∈ LPFownershipRules.midpointOddRadiusFinset M, properHit q r → rawHit q r)
        (hC_gold : antiShieldProperSurvC (LPFownershipRules.midpointOddRadiusFinset M) Q properHit \ L_tail ⊆
          v56GoldbachWitnesses M)
        (hL_sub : L_tail ⊆ antiShieldProperSurvC (LPFownershipRules.midpointOddRadiusFinset M) Q properHit)
        (hL_cov : L_tail ⊆ T.biUnion (fun p =>
          (antiShieldRawSafeH (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit ∪
            antiShieldRescueD (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit properHit).filter (rawHit p)))
        (h_b1_lt :
          (∑ p ∈ T, ((antiShieldRawSafeH (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit ∪
            antiShieldRescueD (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit properHit).filter
              (rawHit p)).card) <
            (antiShieldRawSafeH (LPFownershipRules.midpointOddRadiusFinset M) Q rawHit).card)
    | bilateralOverlap (A_z B_L B_U : Finset ℕ) (U_L U_U I_min : ℕ)
        (hA_sub : A_z ⊆ LPFownershipRules.midpointOddRadiusFinset M)
        (hL_sub : B_L ⊆ A_z) (hU_sub : B_U ⊆ A_z)
        (h_cov : A_z ∩ v56BlockedOffsets M ⊆ B_L ∪ B_U)
        (hUL : B_L.card ≤ U_L) (hUU : B_U.card ≤ U_U)
        (hI : I_min ≤ (B_L ∩ B_U).card)
        (h_strict : U_L + U_U < A_z.card + I_min)
    | tailOwnerSlotCapacity (RayOffsets PhaseSlots : Finset ℕ) (TailCap : ℕ)
        (h_ray_tail : v58PerfectAntiShield M → RayOffsets.card ≤ TailCap)
        (h_ray_phase : v58PerfectAntiShield M → RayOffsets.card ≤ PhaseSlots.card)
        (h_strict : Topologies.Domains.NaturalNumbers.natMin TailCap PhaseSlots.card < RayOffsets.card)
    | upperPrimeSourceBudget (U_bad L_cand : ℕ)
        (h_bad : ((BilateralShieldCoalescence.activeObstructionAlphabet M).biUnion
          (BilateralShieldCoalescence.clippedBadUpperClass M)).card ≤ U_bad)
        (h_cand : L_cand ≤ (BilateralShieldCoalescence.upperPrimeCandidates M).card)
        (h_strict : U_bad < L_cand)
    | primeMidpointDiagonal (hPrime : Nat.Prime M)
  ```
- **Exported Theorems:**
  ```lean
  theorem residualMidpoint_six_le {M : ℕ} (hM : ResidualMidpoint M) :
      6 ≤ M ∧ M ≠ 5
  theorem antiShield_forces_empty_guarded_upper_shield_primes
      {M q_E : ℕ} (hAnti : AntiShieldCountercase M)
      (hqE : BilateralShieldCoalescence.IsFirstNonDivisorPrime M q_E) :
      ∀ g : ℕ, BilateralShieldCoalescence.InGuardedUpperShieldZone M q_E g → ¬ Nat.Prime g
  /-- **V58 Perfect Anti-Shield Equivalences, `(Bool × ℕ)` Owner Partition, V59 Redundancy & Semiprime-Parabola `Ω = 2` Law (`Perfect Anti-Shield` §§3–5, 8.1, 10.3):**
      For every `3 ≤ M`:
      1. `v58ProperBlockedOffsets M = v56BlockedOffsets M`, `v58RawCoveredRays M = v58ProperBlockedOffsets M`,
         and `(v56GoldbachWitnesses M).card + (v56BlockedOffsets M).card = (midpointOddRadiusFinset M).card = (M - 1) / 2`,
      2. **`v58_perfectAntiShield_iff_v56` & Midpoint Composite Necessity:** `v58PerfectAntiShield M ↔ v56AllBlocked M`,
         and `v58PerfectAntiShield M → ¬ Nat.Prime M`,
      3. **Parabola Semiprime-Product Equivalence (§10.3):** for `r ∈ midpointOddRadiusFinset M`,
         `r ∈ v56GoldbachWitnesses M ↔ bigOmega (M ^ 2 - r ^ 2) = 2`, and
         **`v58PerfectAntiShield M ↔ ∀ r ∈ midpointOddRadiusFinset M, 3 ≤ bigOmega (M ^ 2 - r ^ 2)`**,
      4. **Canonical `(Bool × ℕ)` Blocked-Owner Partition & V59C Redundancy Conservation:**
         pairwise-disjoint `v58OwnerFiber M` sums to `(v56BlockedOffsets M).card`, and
         `(v58RawAntiShieldIncidences M).card + (v56GoldbachWitnesses M).card = (midpointOddRadiusFinset M).card + v59RedundancyExcess M`! -/
  theorem v58_perfectAntiShield_v59_redundancy_and_parabola_omega_laws
      {M r : ℕ} (hM : 3 ≤ M) (Keys : Finset (Bool × ℕ))
      (h_cov : ∀ x ∈ v56BlockedOffsets M, v58CanonicalOwnerKey M x ∈ Keys) :
      let Φ_M := LPFownershipRules.midpointOddRadiusFinset M
      v58ProperBlockedOffsets M = v56BlockedOffsets M ∧
      v58RawCoveredRays M = v58ProperBlockedOffsets M ∧
      Φ_M.card = (M - 1) / 2 ∧
      (v56GoldbachWitnesses M).card + (v56BlockedOffsets M).card = Φ_M.card ∧
      (v58PerfectAntiShield M ↔ v56AllBlocked M) ∧
      (v58PerfectAntiShield M → ¬ Nat.Prime M) ∧
      (r ∈ Φ_M →
        (r ∈ v56GoldbachWitnesses M ↔
          Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (M ^ 2 - r ^ 2) = 2)) ∧
      (v58PerfectAntiShield M ↔
        ∀ x ∈ Φ_M, 3 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (M ^ 2 - x ^ 2)) ∧
      (Keys : Set (Bool × ℕ)).PairwiseDisjoint (v58OwnerFiber M) ∧
      (v56BlockedOffsets M).card = (∑ k ∈ Keys, (v58OwnerFiber M k).card) ∧
      (v58RawAntiShieldIncidences M).card = (v56BlockedOffsets M).card + v59RedundancyExcess M ∧
      (v58RawAntiShieldIncidences M).card + (v56GoldbachWitnesses M).card =
        Φ_M.card + v59RedundancyExcess M
  /-- **September `H/D/C` First-Moment Envelope, `V68` Compensated Shield (`G + B = S + J + X`) & Bilateral Overlap (`Conditions H, I` & `§11.2–11.4`):** -/
  theorem september_HDC_v68_compensated_and_bilateral_overlap_laws
      {α : Type*} [DecidableEq α] (P L_tail : Finset α) (Q T : Finset ℕ)
      (rawHit properHit : ℕ → α → Prop)
      (A_z B_L B_U : Finset ℕ)
      {G tailLoss S shUnion B J X S_min B_max J_min U_L U_U I_min : ℕ}
      (h_imp : ∀ q ∈ Q, ∀ x ∈ P, properHit q x → rawHit q x)
      (hL_sub : L_tail ⊆ antiShieldProperSurvC P Q properHit)
      (hL_cov : L_tail ⊆ T.biUnion (fun p =>
        (antiShieldRawSafeH P Q rawHit ∪ antiShieldRescueD P Q rawHit properHit).filter (rawHit p)))
      (h_src : G + tailLoss = S) (h_un : shUnion = tailLoss + J) (h_bud : B = shUnion + X)
      (hB_L : B_L ⊆ A_z) (hB_U : B_U ⊆ A_z) :
      let H := antiShieldRawSafeH P Q rawHit
      let C := antiShieldProperSurvC P Q properHit
      let D := antiShieldRescueD P Q rawHit properHit
      let B₁ := ∑ p ∈ T, ((H ∪ D).filter (rawHit p)).card
      let F_ov := A_z \ (B_L ∪ B_U)
      Disjoint H D ∧ H ⊆ C ∧ C ⊆ H ∪ D ∧ L_tail.card ≤ B₁ ∧
      (B₁ < H.card → (C \ L_tail).Nonempty) ∧
      G + B = S + J + X ∧
      (S_min ≤ S → B ≤ B_max → J_min ≤ J + X → B_max < S_min + J_min → 0 < G) ∧
      F_ov.card + B_L.card + B_U.card = A_z.card + (B_L ∩ B_U).card ∧
      (B_L.card ≤ U_L → B_U.card ≤ U_U → I_min ≤ (B_L ∩ B_U).card →
        U_L + U_U < A_z.card + I_min → F_ov.Nonempty)
  /-- **Master 6-Method Anti-Shield Refutation Theorem (`Step69`):** -/
  theorem master_antiShield_refutation_guarantees_goldbach
      {M : ℕ} (hM : 3 ≤ M) (h_cert : AntiShieldRefutationCertificate M) :
      ¬ v58PerfectAntiShield M ∧ (v56GoldbachWitnesses M).Nonempty
  ```

---

## `#077` — `LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer`
- **Live Module:** [ThreePrimeHorizonPincer.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/ThreePrimeHorizonPincer.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** [Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean) & `Step253b` (**`H_3(M) = natMin (q_1 ^ 2) (q_0 * q_2)`** with $\le 2$ exceptions `q_0^2 - M` and `q_0 * q_1 - M`; `0` `omega`, blocking the refuted `M = 18,754` `q_0 * q_1` / `< 2q_0` trap!) + **Catalog Onset Positions `(s_1, s_2, s_3)`, Positive Prefix Surplus, ESR6 Signed Midpoint-Transport Shield, & Master 10-Route `TenRouteShieldCertificate` (`BC25` / `Step67`)** (`Complete Conditions for Goldbach Pair Preservation` §§3F, 4J, 5).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
  public import LimitsAndBounds.PrimeProgressionPnPlusOneRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer

  @[expose] public section
  ```
- **Exported Definitions & Types (Three-Prime Horizon, Catalog Onsets & Master 10-Route Shield Portfolio):**
  ```lean
  open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)

  /-- Ordered triad `(q_0, q_1, q_2)` of the first three odd primes not dividing `M`. -/
  structure FirstThreeNonDivisorPrimes (M : ℕ) where
    q0 : ℕ
    q1 : ℕ
    q2 : ℕ
    h_primes : Nat.Prime q0 ∧ Nat.Prime q1 ∧ Nat.Prime q2
    h_order : 3 ≤ q0 ∧ q0 < q1 ∧ q1 < q2
    h_ndvd : ¬ (q0 ∣ M) ∧ ¬ (q1 ∣ M) ∧ ¬ (q2 ∣ M)
    h_complete : ∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q2 → ℓ = q0 ∨ ℓ = q1 ∨ ℓ ∣ M

  /-- **Exact Three-Prime Horizon `H_3(M) = natMin (natMin (q_1 ^ 2) (q_0 * q_2)) (q_0 ^ 3)` & Catalog Onsets `(s_1, s_2, s_3)` (`BC25` Routes 1–3, 6):**
      Includes the cubic guard `q_0 ^ 3` for the non-divisor triad `FirstThreeNonDivisorPrimes M`: whenever `5 ≤ q_0` and `q_1 < 2 * q_0`,
      `q_1 ^ 2 < 4 * q_0 ^ 2 < q_0 ^ 3` so `H_3(M) = natMin (q_1 ^ 2) (q_0 * q_2)` identically, while when intermediate primes divide `M`
      (e.g. `(q_0, q_1, q_2) = (3, 7, 11)` at `M = 20` or `(5, 23, 29)` at `M = 969,969` where `5^3 = 125 < min(529, 145) = 145`),
      the `q_0 ^ 3` cap prevents `q_0 ^ 3` from slipping below `min(q_1 ^ 2, q_0 * q_2)`! -/
  def threePrimeHorizonH3 {M : ℕ} (T : FirstThreeNonDivisorPrimes M) : ℕ :=
    natMin (natMin (T.q1 * T.q1) (T.q0 * T.q2)) (T.q0 * T.q0 * T.q0)

  def catalogOnsetS1 {M : ℕ} (T : FirstThreeNonDivisorPrimes M) : ℕ := T.q0 * T.q0 - M
  def catalogOnsetS2 {M : ℕ} (T : FirstThreeNonDivisorPrimes M) : ℕ := T.q0 * T.q1 - M
  def catalogOnsetS3 {M : ℕ} (T : FirstThreeNonDivisorPrimes M) : ℕ := threePrimeHorizonH3 T - M

  /-- **Master 10-Route Shield Certificate Portfolio (`BC25` `MasterTenRouteClassIndex` / `Step67`):**
      Converts any of the 10 Shield preservation/capacity routes (plus the prime-midpoint diagonal) into a certified Goldbach pair! -/
  inductive TenRouteShieldCertificate (M : ℕ) : Prop where
    | route1_window1InitialScreened (T : FirstThreeNonDivisorPrimes M) (r : ℕ)
        (hr_mem : r ∈ LPFownershipRules.midpointOddRadiusFinset M)
        (hr_pos : 1 ≤ r) (hr_cop : Nat.Coprime M r) (hp_low : Nat.Prime (M - r))
        (h_lt_s1 : M + r < T.q0 * T.q0)
    | route2_window2InterchannelScreened (T : FirstThreeNonDivisorPrimes M) (r : ℕ)
        (hr_mem : r ∈ LPFownershipRules.midpointOddRadiusFinset M)
        (hr_pos : 1 ≤ r) (hr_cop : Nat.Coprime M r) (hp_low : Nat.Prime (M - r))
        (h_gt_s1 : T.q0 * T.q0 < M + r) (h_lt_s2 : M + r < T.q0 * T.q1)
        (h_lt_H3 : M + r < threePrimeHorizonH3 T)
    | route3_window3SecondGapScreened (T : FirstThreeNonDivisorPrimes M) (r : ℕ)
        (hr_mem : r ∈ LPFownershipRules.midpointOddRadiusFinset M)
        (hr_pos : 1 ≤ r) (hr_cop : Nat.Coprime M r) (hp_low : Nat.Prime (M - r))
        (h_gt_s2 : T.q0 * T.q1 < M + r) (h_lt_s3 : M + r < threePrimeHorizonH3 T)
    | route4_obstructionFreePrefix (r_E g : ℕ)
        (h_fmp : BilateralShieldCoalescence.IsFirstMissingPrime (2 * M) r_E)
        (hg_mem : g ∈ BilateralShieldCoalescence.shieldProtectedTail M r_E)
    | route5_positiveStridePrefix (StrideCeiling : ℕ) (PrefixUpperPrimes Obstructed : Finset ℕ)
        (h_sub : PrefixUpperPrimes ⊆ BilateralShieldCoalescence.upperPrimeCandidates M)
        (h_cov : (PrefixUpperPrimes.filter (fun g => ¬ Nat.Prime (2 * M - g))) ⊆ Obstructed)
        (h_ceil : Obstructed.card ≤ StrideCeiling)
        (h_surplus : StrideCeiling + 1 ≤ PrefixUpperPrimes.card)
    | route6_physicalCoalescence (T : FirstThreeNonDivisorPrimes M) (K_scr : Finset ℕ)
        (h_sub : K_scr ⊆ LPFownershipRules.midpointOddRadiusFinset M)
        (h_valid : ∀ r ∈ K_scr, 1 ≤ r ∧ Nat.Coprime M r ∧ Nat.Prime (M - r) ∧ M + r < threePrimeHorizonH3 T)
        (h_card3 : 3 ≤ K_scr.card)
    | route7_strictCountBounds (U_block L_cand : ℕ)
        (h_block : ((BilateralShieldCoalescence.activeObstructionAlphabet M).biUnion
          (BilateralShieldCoalescence.clippedBadUpperClass M)).card ≤ U_block)
        (h_cand : L_cand ≤ (BilateralShieldCoalescence.upperPrimeCandidates M).card)
        (h_strict : U_block < L_cand)
    | route8_rawCatalogCardLtScreened (K_scr H_cat : Finset ℕ)
        (h_sub : K_scr ⊆ LPFownershipRules.midpointOddRadiusFinset M)
        (h_low : ∀ r ∈ K_scr, Nat.Prime (M - r))
        (h_cov : (K_scr.filter (fun r => ¬ Nat.Prime (M + r))) ⊆ H_cat)
        (h_route8 : H_cat.card + 1 ≤ K_scr.card)
    | route9_disjointCatalogExcessCredit (K_scr K_comp H_rad : Finset ℕ)
        (h_sub : K_scr ⊆ LPFownershipRules.midpointOddRadiusFinset M)
        (h_low : ∀ r ∈ K_scr, Nat.Prime (M - r))
        (h_comp : K_scr.filter (fun r => ¬ Nat.Prime (M + r)) ⊆ K_comp)
        (h_rad : K_comp ⊆ H_rad)
        (h_route9 : H_rad.card + 1 ≤ K_scr.card + (H_rad \ K_comp).card)
    | route10_primeCofactorWindowEnvelope (K_scr K_comp H_rad : Finset ℕ) (EnvSum Credit : ℕ)
        (h_sub : K_scr ⊆ LPFownershipRules.midpointOddRadiusFinset M)
        (h_low : ∀ r ∈ K_scr, Nat.Prime (M - r))
        (h_comp : K_scr.filter (fun r => ¬ Nat.Prime (M + r)) ⊆ K_comp)
        (h_rad : K_comp ⊆ H_rad)
        (h_env : H_rad.card ≤ EnvSum)
        (h_cred : Credit ≤ (H_rad \ K_comp).card)
        (h_route10 : EnvSum + 1 ≤ K_scr.card + Credit)
    | route0_primeMidpointDiagonal (hPrime : Nat.Prime M)
  ```
- **Exported Theorems:**
  ```lean
  theorem threePrimeHorizon_at_most_two_composite_exceptions
      {M r : ℕ} (T : FirstThreeNonDivisorPrimes M)
      (hr_pos : 1 ≤ r) (h_odd : (M + r) % 2 = 1) (hr_cop : Nat.Coprime M r)
      (h_lt_H3 : M + r < threePrimeHorizonH3 T)
      (h_comp : ¬ Nat.Prime (M + r)) :
      (T.q1 < 2 * T.q0 → 5 ≤ T.q0 → threePrimeHorizonH3 T = natMin (T.q1 * T.q1) (T.q0 * T.q2)) ∧
      (M + r = T.q0 * T.q0 ∨ M + r = T.q0 * T.q1)
  /-- **Condition F Positive Prefix Surplus & Condition J ESR6 Signed Midpoint-Transport Shield (`Step67` Rules S7, S10):** -/
  theorem positive_prefix_surplus_and_esr6_transport_shield
      {M StrideCeiling W_curr W_next Loss Gain Entrants LossCeiling GainFloor EntrantFloor : ℕ}
      (PrefixUpperPrimes Obstructed : Finset ℕ) :
      (PrefixUpperPrimes ⊆ BilateralShieldCoalescence.upperPrimeCandidates M →
        (PrefixUpperPrimes.filter (fun g => ¬ Nat.Prime (2 * M - g))) ⊆ Obstructed →
        Obstructed.card ≤ StrideCeiling →
        StrideCeiling + 1 ≤ PrefixUpperPrimes.card →
        ∃ g ∈ PrefixUpperPrimes, Nat.Prime g ∧ Nat.Prime (2 * M - g)) ∧
      (W_next + Loss = W_curr + Gain + Entrants →
        Loss ≤ LossCeiling → GainFloor ≤ Gain → EntrantFloor ≤ Entrants →
        LossCeiling < W_curr + GainFloor + EntrantFloor →
        (W_curr + GainFloor + EntrantFloor) - LossCeiling ≤ W_next ∧ 0 < W_next)
  /-- **Master 10-Route Shield Portfolio Theorem (`BC25` `master_ten_route_class_eliminates_midpoint` / `Step67`):**
      For every `3 ≤ M`, any `TenRouteShieldCertificate M` guarantees an explicit physical radius
      `R ∈ midpointOddRadiusFinset M` with `Nat.Prime (M - R) ∧ Nat.Prime (M + R)`! -/
  theorem master_ten_route_shield_guarantees_goldbach
      {M : ℕ} (hM : 3 ≤ M) (h_cert : TenRouteShieldCertificate M) :
      ∃ R ∈ LPFownershipRules.midpointOddRadiusFinset M,
        Nat.Prime (M - R) ∧ Nat.Prime (M + R)
  theorem catalogOnset_order_and_horizon_eq {M : ℕ} (T : FirstThreeNonDivisorPrimes M) :
      catalogOnsetS1 T ≤ catalogOnsetS2 T ∧
      (T.q1 ≤ T.q0 * T.q0 → catalogOnsetS2 T ≤ catalogOnsetS3 T) ∧
      (M ≤ T.q0 * T.q0 → M + catalogOnsetS1 T = T.q0 * T.q0) ∧
      (M ≤ T.q0 * T.q1 → M + catalogOnsetS2 T = T.q0 * T.q1) ∧
      (M ≤ threePrimeHorizonH3 T → M + catalogOnsetS3 T = threePrimeHorizonH3 T)
  ```

---

## `#078` — `LimitsAndBounds.PrimeGaps.MaxNextPrimeGap`
- **Live Module:** [MaxNextPrimeGap.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxNextPrimeGap.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Clean-room synthesis of consecutive composite run bounds & Bertrand gap cap $p_{n+1} - p_n < p_n$.
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.GPFownershipRules
  public import LimitsAndBounds.UniversalExactSpeciesDensities

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxNextPrimeGap

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- A consecutive odd composite run `[x_0, x_0 + 2 * (L - 1)]` of `L` odd composite coordinates. -/
  def IsOddCompositeRun (x_0 L : ℕ) : Prop :=
    3 ≤ x_0 ∧ x_0 % 2 = 1 ∧
    ∀ j < L, CompositeKnowledgeRules.IsProperComposite (x_0 + 2 * j)
  ```
- **Exported Theorems:**
  ```lean
  theorem oddCompositeRun_active_lpf_bound {x_0 L : ℕ}
      (hRun : IsOddCompositeRun x_0 L) {j : ℕ} (hj : j < L) :
      let x := x_0 + 2 * j
      3 ≤ LPFownershipRules.lpfOf x ∧
      LPFownershipRules.lpfOf x ≤ Topologies.Domains.NaturalNumbers.isqrtExec (x_0 + 2 * L)
  /-- **`OSP-04` Post-Cube-Root Higher-Omega Extinction (`u < q_next ^ 3` rough ⟹ `Ω(u) ≤ 2`):** -/
  theorem post_cube_root_omega_ge_three_empty {q_next u : ℕ}
      (hu2 : 2 ≤ u) (h_rough : q_next ≤ LPFownershipRules.lpfOf u) (h_cb : u < q_next ^ 3) :
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega u = 1 ∨
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega u = 2
  /-- **`OSP-04` Quotient-Retaining Cube-Root Cofactor Automatic Primality (`PREF-1`, `Z := u / d < q_next ^ 2`):** -/
  theorem cube_root_cofactor_automatic_primality {q_next u d : ℕ}
      (hd2 : 2 ≤ d) (h_dvd : d ∣ u)
      (h_rough : ∀ p : ℕ, Nat.Prime p → p < q_next → ¬ (p ∣ (u / d)))
      (h_gt1 : 1 < u / d) (h_sq : u / d < q_next * q_next) :
      let Z := u / d
      d * Z = u ∧ Z ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  /-- **`v1.5.5` Carrier Continuity: Sub-Cubic `q_next`-Rough 10-Species Extinction & `.P_B` Cofactor Automatic Primality:** -/
  theorem scopedCarrier_subCubic_higherOmega_species_empty {A q_next : ℕ}
      (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
      (hq : 2 ≤ q_next)
      (h_sub : ∀ n ∈ S.carrier, q_next ≤ LPFownershipRules.lpfOf n ∧ n < q_next ^ 3) :
      let S_omega3 : List ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14 :=
        [.SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A, .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C]
      (∀ sp ∈ S_omega3, S.speciesFiber sp = ∅) ∧
      (∀ n ∈ S.speciesFiber .P_B,
        (S.sampleAt n).lpfCofactor ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)
  ```

---

## `#079` — `LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity`
- **Live Module:** [MaxNextPrimeGapInjectivity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxNextPrimeGapInjectivity.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** `< 2q_0` odd-wheel LPF owner injectivity on `W_s`-rough composite runs (`Step253a` `odd_wheel_preclipped_cell_composite_owner_bijOn` pattern, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
  public import LimitsAndBounds.LPFownershipRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem rough_odd_composite_lpf_injOn_short_cell
      {W_s q_up x_0 : ℕ} (S : Finset ℕ)
      (h_odd : ∀ x ∈ S, x % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite x)
      (h_rough : ∀ x ∈ S, q_up ≤ LPFownershipRules.lpfOf x)
      (h_cell : ∀ x ∈ S, x_0 ≤ x ∧ x < x_0 + 2 * q_up) :
      Set.InjOn LPFownershipRules.lpfOf (↑S : Set ℕ) ∧
      S.card ≤ (S.image LPFownershipRules.lpfOf).card
  /-- **Short-Cell Antitone Odd-Cofactor Spacing (`Z_2 + 2 ≤ Z_1`) & Square Floor (`q_max ^ 2 ≤ B`, `Bypassing` pp. 67–69, `R15`):** -/
  theorem rough_cell_antitone_cofactor_spacing_and_upper_floor
      {q_up x_0 B x₁ x₂ q₁ q₂ : ℕ}
      (hx₁ : x₁ % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite x₁)
      (hx₂ : x₂ % 2 = 1 ∧ CompositeKnowledgeRules.IsProperComposite x₂)
      (hq₁_lpf : q₁ = LPFownershipRules.lpfOf x₁)
      (hq₂_dvd : q₂ ∣ x₂) (hq₂_odd : q₂ % 2 = 1)
      (h_rough : q_up ≤ q₁) (hq_lt : q₁ < q₂)
      (h_cell₁ : x_0 ≤ x₁ ∧ x₁ < x_0 + 2 * q_up)
      (h_cell₂ : x_0 ≤ x₂ ∧ x₂ < x_0 + 2 * q_up)
      (hx₂_le_B : x₂ ≤ B) (hq₂_lpf : q₂ = LPFownershipRules.lpfOf x₂) :
      let Z₁ := x₁ / q₁
      let Z₂ := x₂ / q₂
      Z₂ + 2 ≤ Z₁ ∧ q₂ * q₂ ≤ B
  ```

---

## `#080` — `LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator`
- **Live Module:** [MaxPrimeGapGenerator.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxPrimeGapGenerator.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** Origin-Collimated vs. Burau De-Collimated gap generator laws (`TP-CC.pdf` pp. 25–27) + **`R_Q / T_Q` Species-Resolved Maximal-Gap Budget** (`README_5UP_RecordGap_BurauPrefixTensor_v4` §2: `N_{PA}(R_Q) = |R_Q| - B_Q ≥ |R_Q| - T_Q`) + **`Step232` Anchored Gap Occupancy & Survivor Extraction** (`anchored_survivor_of_computed_gap`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity
  public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Primorial-shifted Burau de-collimation anchor `N = X_0 * W_s` used to phase-shift `q ≥ q_up` onto `W_s`-rough slots. -/
  structure DeCollimatedGapCandidate where
    W_s : ℕ
    X_0 : ℕ
    halfSpan : ℕ
    hW : 2 ≤ W_s
    hX : 1 ≤ X_0

  /-- `BurauPrefixTensor_v4` §2: Odd coordinates in `[lo, hi]` surviving proper small-root strikes `q ≤ Q` (`q^2 ≤ n → ¬ q ∣ n`, `0` `decide`). -/
  def smallRootSurvivorSetRQ (Q lo hi : ℕ) : Finset ℕ :=
    let P_sm := (Finset.Icc 3 Q).filter (fun q => Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅)
    (Finset.Icc lo hi).filter (fun n =>
      Nat.ble 2 n && (n % 2 == 1) &&
      (P_sm.filter (fun q => Nat.ble (q * q) n && (n % q == 0)) == ∅))

  /-- Raw future-strike sum `T_Q(lo, hi) = ∑_{Q < q ≤ ⌊√hi⌋ prime} #{n ∈ R_Q | q * q ≤ n ∧ q ∣ n}` (`0` `decide`). -/
  def rawFutureStrikeBudgetTQ (Q lo hi : ℕ) : ℕ :=
    let RQ := smallRootSurvivorSetRQ Q lo hi
    ∑ q ∈ (Finset.Icc (Q + 1) (Topologies.Domains.NaturalNumbers.isqrtExec hi)).filter
        (fun q => Nat.ble 2 q && (Topologies.Domains.PvenDomains.detectionZeroSupport q == ∅)),
      (RQ.filter (fun n => Nat.ble (q * q) n && (n % q == 0))).card
  ```
- **Exported Theorems:**
  ```lean
  theorem origin_collimated_vs_decollimated_crt_modulus
      (C : DeCollimatedGapCandidate) (strands : Finset ℕ)
      (h_cop : ∀ q ∈ strands, Nat.Prime q ∧ ¬ (q ∣ C.W_s)) :
      Nat.Coprime C.W_s (∏ q ∈ strands, q)
  /-- `BurauPrefixTensor_v4` §2: Whenever `|R_Q| > T_Q`, `[lo, hi]` is guaranteed to contain at least `|R_Q| - T_Q` odd primes! -/
  theorem rq_minus_tq_certifies_prime_survivors {Q lo hi : ℕ} :
      (smallRootSurvivorSetRQ Q lo hi).card - rawFutureStrikeBudgetTQ Q lo hi ≤
        ((Finset.Icc lo hi).filter (fun p => p % 2 = 1 ∧ Nat.Prime p)).card
  ```

---

## `#081` — `LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate`
- **Live Module:** [FibonacciGapGrowthRate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/FibonacciGapGrowthRate.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false)`
- **Allowed Source Provenance:** First-order wave-sum square-onset gap expansion (`TP-CC.pdf` `counter_case_gap_ge_four_expands_segment` + `LucasLimiters`, `0` `omega`).
- **Exact Module Header:**
  ```lean
  module

  public import LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
  public import FlickerWaveform.Evolution.LucasLimiters

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem prime_gap_square_onset_wave_sum_identity
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) :
      A.p_next * A.p_next - A.p_curr * A.p_curr =
        (A.p_next - A.p_curr) * (A.p_curr + A.p_next)
  theorem gap_ge_four_expands_square_segment
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      (h_gap : 4 ≤ A.p_next - A.p_curr) :
      4 * (A.p_curr + A.p_next) ≤ A.p_next * A.p_next - A.p_curr * A.p_curr
  /-- **Clamped Fibonacci–Lucas Pocket Interleaving (`F_n < L_{n-1} < F_{n+1} < L_n` for `4 ≤ n`, `R14`):** -/
  theorem fib_lucas_clamped_pocket_bounds {n : ℕ} (hn4 : 4 ≤ n) :
      FlickerWaveform.Evolution.FibonacciGearTransitions.fibExec n <
        FlickerWaveform.Evolution.LucasLimiters.lucasExec (n - 1) ∧
      FlickerWaveform.Evolution.LucasLimiters.lucasExec (n - 1) <
        FlickerWaveform.Evolution.FibonacciGearTransitions.fibExec (n + 1) ∧
      FlickerWaveform.Evolution.FibonacciGearTransitions.fibExec (n + 1) <
        FlickerWaveform.Evolution.LucasLimiters.lucasExec n
  ```
