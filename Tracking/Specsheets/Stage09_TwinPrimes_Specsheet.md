# Stage 9 Specsheet — `TwinPrimes/` (`6` Modules: `#115`–`#118` [`v1.8.0`], `#142` [`v1.13.1`], `#149` [`v1.14.1`])

- **Folder:** [TwinPrimes/](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes) (`6` activated standalone extension modules: `#115`–`#118` [`v1.8.0`] + `#142` `TwinLowerRailSquareImmunityWeld` [`v1.13.1`] + `#149` `SignedPolignacTwinBridge` [`v1.14.1`]; full declaration specs for `#142` and `#149` reside in [Stage12_SignedIntegerExtension_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage12_SignedIntegerExtension_Specsheet.md); **`0` Main Backbone modules in Stages 1–8 depend on `TwinPrimes/`**)
- **Stage Role:** Clean-room synthesis of [TP-CC.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TP-CC.pdf) (`TwinPrimeFlickerCounterCase_v2.lean`), the **Twin-Flicker `T1`–`T5` / Cofactor-Space Checkpoint (`2026-10-13`)**, **Track C Exponent vs. Twin CRT Note**, **`K09-008` `TwinPrime.lean`**, **Twin Prime Proof Strategy v2 (`U1`–`U12`, `R0`–`R8_FormalBridge.lean` Fix2)**, **Path B Lean Roadmap (`L0`–`L10`)**, and Stage 12 `!0`/lower-rail extensions (`#142`, `#149`) into six modular, `0`-`omega`, `0`-`decide`, `0`-`sorry`, `0`-`axiom` files wired directly into the `ExactFlickerTheorem` backbone.
- **Quarantine Summary:** `6 / 6` Discrete `ℕ / ℤ / ℚ` (`quarantined_rc: false`; **`0` `ℝ`/`ℂ` imports**).

---

## Twin-Prime Proof Structure, Certainty Guard (`C0`/`C1` vs. `C2`/`C3`) & `L0`–`L10` / `U1`–`U12` Crosswalk

Stage 9 enforces strict quantifier and certainty separation (`STRUCT-∞ ≠ TP-∞`):

| Roadmap / Inventory Gate | Mathematical Statement (`C0`/`C1` Universal) | Canonical Stage 9 Module | Falsified Heuristic Barred (`GUARD-01` / `GUARD-39`) |
|---|---|---|---|
| **`L1`–`L3` / `U1`–`U4` / `T2`** | Wave invariance `gcd(x_j(x_j+2), W)`, paired Prefix capacity `∏_{3≤p≤P}(p-2)`, `STRUCT-∞` (`x = kW - 1 > H`), 2 external phases (`q - 2` capacity), `T2` recurrence `Δ_new = (q - 2)Δ_old + Q_old(2S - qR_q)`, & pure-`ℚ` `K09-008` model | `#115` (`TwinWaveFunctions`) | Fixed-`P` CRT alone does **not** imply `TP-∞` (`(119, 121) = (7·17, 11^2)` survives `W = 30`); `|Z_q| ≤ 12` fails at 1B (`12.612`) & 10B (`17.870`). |
| **`L5`–`L7` / `U5`, `U8`–`U10` / `T4`–`T5`** | Cube-root `X < q^3` semiprime rail `y = q * p` (`q ≤ p` prime), unique mod-3 `+2` orientation, opposite-endpoint dichotomy, single forbidden nonzero cofactor residue `p ≡ ±2q⁻¹ (mod ℓ)` (`(ℓ-2)/(ℓ-1)`), `T5` `J_ℓ = C_- - (ℓ-1)M_ℓ` & `E_new = (ℓ-2)E_old + B_old J_ℓ`, `ℚ` Flicker split, & `P(n+1)` proper first-owner | `#116` (`TwinReciprocalSegmentReduction`) | Naïve uniform cofactor ceiling `M_ℓ ≤ ⌈C_- / (ℓ - 1)⌉` is **false** (`R3`: `q = 1279, ℓ = 41, C_- = 154, M_ℓ = 5 > 4, J_ℓ = -46`). |
| **`U6` & Mod-24 Polarity** | Lower-rail `6k - 1` square immunity, upper-rail `6k + 1 = T^2 → 4 ∣ k`, twin-center `m = p + 1 ≡ 0 (mod 6)` (`m % 12 ∈ {0, 6}`), `W ≡ 2 (mod 4)` odd-`Γ` swap vs. even-`Γ` `Q_{j,0} = Q_{j,2}` balance | `#117` (`TwinMod24ParityExclusion`) | Equal structural mod-4 center counts do not imply equal realized prime-pair counts in a single short window. |
| **`L4`, `L8`–`L10` / `U7`, `U11`–`U12` (`R8 Fix2`)** | `Candidates = Survivors ⊔ Failed`, `RETURN-TRANSFER` (`S_{j+L_Q} + H_{j+L_Q} = S_j + H_j`), stage-`s` M6.4 collimation ledger, & **`allH_twin_of_independent_unique_loss_bound`** (`L8`/`L9` open gate isolated cleanly as explicit hypothesis!) | `#118` (`TwinSegmentRelayAndBisection`) | Fixed-width windows (`R7` `[501, 510]` has `0` twins) and raw return monotonicity (`R5` `L_Q = 1001` drops `20 → 4`) are **never** assumed; interval selector `[lower H, upper H]` & support `W_fn H` may grow with `H`. |
| **Stage 12 Lower-Rail Weld (`v1.13.1`)** | `6k + 5` distinct-factor signed lower-rail immunity welded to `#117`/`#140` (full spec in [Stage12 Specsheet](Stage12_SignedIntegerExtension_Specsheet.md)) | `#142` (`TwinLowerRailSquareImmunityWeld`) | Lower-rail square exclusion without signed `!0` compatibility is barred. |
| **Post-`!0` Signed Polignac & Twin Bridge (`v1.14.1`)** | Strict `!0` Pre-Goldbach / Post-Polignac trichotomy & `8/8` Mod-30 wheel square immunity (full spec in [Stage12 Specsheet](Stage12_SignedIntegerExtension_Specsheet.md)) | `#149` (`SignedPolignacTwinBridge`) | Does not assume prime survival from Mod-30 square immunity alone. |

---

## `#115` — `TwinPrimes.TwinWaveFunctions`
- **Live Module:** [TwinWaveFunctions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinWaveFunctions.lean)
- **Quarantine Status:** `Parked Discrete Extension (quarantined_rc: false)`
- **Allowed Source Provenance:** [TP-CC.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TP-CC.pdf) §§1–2 + **Twin-Flicker Checkpoint §§1–3, 5, 7 (`T2` Signed Phase-Capacity Recurrence & Canonical `q`-Rough Window)** + **Proof Strategy `U1`–`U4` (`STRUCT-∞` & `(119, 121)` CRT Separation)** + **`K09-008` `TwinPrime.lean` (Pure-`ℚ` Conditional Finite Model)**.
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
  public import Topologies.PrimeModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Lower and upper rails `(6k - 1, 6k + 1)` of the `5UP` (`P_2# = 6`) twin slot `k ≥ 1`. -/
  def TwinMinus (k : ℕ) : ℕ := 6 * k - 1
  def TwinPlus  (k : ℕ) : ℕ := 6 * k + 1

  def IsTwinPrimeSlot (k : ℕ) : Prop :=
    TwinMinus k ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
    TwinPlus  k ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier

  /-- General `+2` twin predicate `TwinAt p` & `W`-structural admissibility `StructuralAt W p` (`R8_FormalBridge` Fix2 / `L1`). -/
  def TwinAt (p : ℕ) : Prop :=
    p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
    (p + 2) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier

  def StructuralAt (W p : ℕ) : Prop :=
    Nat.Coprime p W ∧ Nat.Coprime (p + 2) W

  /-- Paired `+2` Wave endpoints `L_j(r) = jB + r`, `U_j(r) = jB + r + 2`, Prefix slot set `A_W^(2)`, & canonical `q`-rough window `S_q(B_lo, X_hi)`. -/
  def twinWaveLower (B j r : ℕ) : ℕ := j * B + r
  def twinWaveUpper (B j r : ℕ) : ℕ := j * B + r + 2

  def pairedPrefixAdmissibleSlots (W : ℕ) : Finset ℕ :=
    (Finset.range W).filter (StructuralAt W)

  noncomputable def canonicalQRoughPairWindow (B_lo X_hi q : ℕ) : Finset ℕ :=
    (Finset.Icc B_lo (X_hi - 2)).filter (fun x =>
      ∀ ℓ ∈ (Finset.Ico 2 q).filter Nat.Prime, ¬ (ℓ ∣ x * (x + 2)))

  /-- `T2` local stage gain `G_q = 2S - q R_q` and integer phase-capacity discrepancy `Δ = Q S - L A_q` (`Twin-Flicker` §5). -/
  def t2StageGainInt (S R_q q : ℕ) : ℤ := 2 * (S : ℤ) - (q : ℤ) * (R_q : ℤ)
  def t2DiscrepancyInt (Q S L A_q : ℕ) : ℤ := (Q : ℤ) * (S : ℤ) - (L : ℤ) * (A_q : ℤ)

  /-- Pure-`ℚ` finite twin-density lower model `L_twin(N) = N * (∏_{p ∈ P_N} (1 - 1/p))^2` (`P_N = {2 ≤ p ≤ ⌊√(2N)⌋ prime}`, `K09-008` `TwinPrime.lean` / `CS8.1`, `0` `ℝ`!). -/
  noncomputable def twinFiniteDensityModelQ (N_max : ℕ) : ℚ :=
    let P_N := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * N_max))).filter Nat.Prime
    (N_max : ℚ) * (∏ p ∈ P_N, (1 - (1 : ℚ) / (p : ℚ))) ^ 2

  def WaveHitsMinus (q k : ℕ) : Prop := TwinMinus k % q = 0
  def WaveHitsPlus  (q k : ℕ) : Prop := TwinPlus  k % q = 0
  def WaveObstructsSlot (q k : ℕ) : Prop := WaveHitsMinus q k ∨ WaveHitsPlus q k

  def ObstructedByActiveWave (p_curr k : ℕ) : Prop :=
    ∃ q : ℕ, 5 ≤ q ∧ q ≤ p_curr ∧ Nat.Prime q ∧ WaveObstructsSlot q k

  /-- First wave-segment window `(p_curr^2, p_next^2)` of `6k ± 1` indices anchored by `ConsecutivePrimeSegmentAnchor`. -/
  def InFirstWaveSegment (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (k : ℕ) : Prop :=
    1 ≤ k ∧ A.p_curr * A.p_curr < TwinMinus k ∧ TwinPlus k < A.p_next * A.p_next

  /-- **FTDM-Modulated Twin-Pair Carrier (`PREF-1` Quotients + `PREF-2` Untrimmed Window + `PREF-4` RSC Identities):**
      Consumes `#064`'s `buildFTDMLocalWindowSet A lo (hi + 2)` directly so every candidate `x ∈ [lo, hi]` carries
      paired `(sampleAt x, sampleAt (x + 2))` with `(waveQuot, waveSlot)` quotients and band-decoded `IndexedRSC5Tuple`! -/
  structure TwinModulatedPairSample (A : ℕ) where
    lower : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A
    upper : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A
    deriving DecidableEq, Repr

  def buildTwinModulatedWindow (A lo hi : ℕ) (hlo : 2 ≤ lo) :
      Finset (TwinModulatedPairSample A) :=
    let L := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet A lo (hi + 2) hlo
    (Finset.Icc lo hi).image (fun x => { lower := L.sampleAt x, upper := L.sampleAt (x + 2) })
  ```
- **Exported Theorems:**
  ```lean
  theorem wheel_6k_pm1_coprime_2_3 {k : ℕ} (hk : 1 ≤ k) :
      TwinMinus k % 2 = 1 ∧ TwinPlus k % 2 = 1 ∧
      TwinMinus k % 3 = 2 ∧ TwinPlus k % 3 = 1
  theorem single_wave_never_hits_both {q k : ℕ} (hq : 5 ≤ q) (hk : 1 ≤ k)
      (h_minus : WaveHitsMinus q k) (h_plus : WaveHitsPlus q k) : False
  theorem flicker_open_states_ge_three {q : ℕ} (hq : 5 ≤ q) :
      3 ≤ q - 2
  /-- **`U1`–`U3` (`L1`, `L3`): Wave Invariance, Exact Paired Prefix Capacity `∏_{3 ≤ p ≤ P}(p - 2)`, `STRUCT-∞` & `(119, 121)` CRT Separation:** -/
  theorem primorial_paired_capacity_and_unbounded_structural_starts
      {P B j r H : ℕ} (hP3 : 3 ≤ P) :
      let W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo P
      (W ∣ B → (StructuralAt W (twinWaveLower B j r) ↔ StructuralAt W r)) ∧
      (pairedPrefixAdmissibleSlots W).card =
        (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (p - 2)) ∧
      (∃ x : ℕ, H < x ∧ StructuralAt W x) ∧
      (StructuralAt 30 119 ∧ ¬ TwinAt 119)
  /-- **`U4` & `T2` (`L2`, `Twin-Flicker` §§2, 5): External-Prime Two-Phase Capacity `q - 2` & Exact `T2` Discrepancy Recurrence:** -/
  theorem external_prime_two_phases_and_t2_recurrence
      {B q r Q_old S_before S_after R_q L A_old : ℕ}
      (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hcop : Nat.Coprime B q)
      (h_step : S_after + R_q = S_before) :
      (((Finset.range q).filter (fun j =>
          ¬ (q ∣ twinWaveLower B j r) ∧ ¬ (q ∣ twinWaveUpper B j r))).card = q - 2) ∧
      t2DiscrepancyInt (q * Q_old) S_after L ((q - 2) * A_old) =
        ((q - 2 : ℕ) : ℤ) * t2DiscrepancyInt Q_old S_before L A_old +
        (Q_old : ℤ) * t2StageGainInt S_before R_q q
  /-- **`K09-008` `TwinPrime.lean` Conditional Finite Positivity Bridge (Pure `ℚ`, `0` `ℝ`):** -/
  theorem k09_008_finite_twin_positivity_bridge_rat {N_max : ℕ} (hN : 2 ≤ N_max)
      (h_bridge : twinFiniteDensityModelQ N_max ≤
        (((Finset.Icc 2 N_max).filter (fun x => Nat.Prime x ∧ Nat.Prime (x + 2))).card : ℚ)) :
      0 < twinFiniteDensityModelQ N_max ∧
      ∃ x ∈ Finset.Icc 2 N_max, TwinAt x
  /-- **Track C Distinct-Prime Strike vs. Exponent Multiplicity Invariance (`27 = 3^3` has `1` distinct strike, `bigOmega = 3`):** -/
  theorem distinct_strike_iff_pos_eDepth_and_cube_witness {p x : ℕ}
      (hp : Nat.Prime p) (hx1 : 1 ≤ x) :
      (p ∣ x ↔ 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p) ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega 27 = 1 ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega 27 = 3
  /-- **`v1.5.5` Carrier Continuity: `buildTwinModulatedWindow` Quotient Reconstruction & `.P_A × .P_A ↔ TwinAt` Soundness:** -/
  theorem twinModulatedWindow_sound_and_PA_PA_iff_twinAt
      {A lo hi : ℕ} (hA : 1 ≤ A) (hlo : 2 ≤ lo) :
      ∀ P ∈ buildTwinModulatedWindow A lo hi hlo,
        P.upper.n = P.lower.n + 2 ∧
        A * P.lower.waveQuot + P.lower.waveSlot = P.lower.n ∧
        A * P.upper.waveQuot + P.upper.waveSlot = P.upper.n ∧
        ((P.lower.species14 = .P_A ∧ P.upper.species14 = .P_A) ↔ TwinAt P.lower.n)
  ```

---

## `#116` — `TwinPrimes.TwinReciprocalSegmentReduction`
- **Live Module:** [TwinReciprocalSegmentReduction.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinReciprocalSegmentReduction.lean)
- **Quarantine Status:** `Parked Discrete Extension (quarantined_rc: false)`
- **Allowed Source Provenance:** [TP-CC.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TP-CC.pdf) §§3, 5 + **Twin-Flicker Checkpoint §§8–19, 22 (`T4` Cube-Root Semiprime Rail `y = q * p`, Unique Mod-3 Orientation, Single Forbidden Nonzero Cofactor Residue `±2q⁻¹ mod ℓ`, `T5` `J_ℓ` / `E_k` Recurrence & `ℚ` Flicker Split; `R8 Fix2` `t5_signed_local` / `t5_cumulative_stage`)** + **Proof Strategy `U5`, `U8`–`U10` (`L5`–`L7`)**.
- **Exact Module Header:**
  ```lean
  module

  public import TwinPrimes.TwinWaveFunctions
  public import Operations.ReciprocityRules.ReciprocalRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.TwinPrimes.TwinReciprocalSegmentReduction

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  /-- Reciprocal SqRt Segment Reduction Contract: every non-twin slot `k` in `(p_curr^2, p_next^2)`
      is obstructed by an active prime wave `5 ≤ q ≤ p_curr`. -/
  def ReciprocalSegmentReduction
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) : Prop :=
    ∀ k : ℕ, TwinWaveFunctions.InFirstWaveSegment A k →
      ¬ TwinWaveFunctions.IsTwinPrimeSlot k →
      TwinWaveFunctions.ObstructedByActiveWave A.p_curr k

  /-- **`T4` Unique Mod-3 Semiprime-Rail Orientation (`(q*p - 2, q*p)` vs. `(q*p, q*p + 2)`, `Twin-Flicker` §9 / `L5`):** -/
  inductive SemiprimeRailSide where
    | MinusTwo -- (q*p) % 3 = 1 ⟹ x = q*p - 2
    | PlusTwo  -- (q*p) % 3 = 2 ⟹ x = q*p
    deriving DecidableEq, Repr

  def semiprimeRailSideOf (q p : ℕ) : SemiprimeRailSide :=
    if (q * p) % 3 == 1 then .MinusTwo else .PlusTwo

  def semiprimeRailLower (q p : ℕ) : ℕ :=
    match semiprimeRailSideOf q p with
    | .MinusTwo => q * p - 2
    | .PlusTwo  => q * p

  /-- **`T5` Exact Finite Cofactor-Mask Local Discrepancy `J_ℓ`, Cumulative `E_k`, & Complete Cofactor Product `D(q)` (`Twin-Flicker` §§14, 16–19; `R8 Fix2`):** -/
  def t5LocalDiscrepancyInt (ℓ C_before M_ℓ : ℕ) : ℤ :=
    (C_before : ℤ) - ((ℓ - 1 : ℕ) : ℤ) * (M_ℓ : ℤ)

  def t5CumulativeDiscrepancyInt (B_k C_k A_k C_0 : ℕ) : ℤ :=
    (B_k : ℤ) * (C_k : ℤ) - (A_k : ℤ) * (C_0 : ℤ)

  noncomputable def completeCofactorCapacityQ (q : ℕ) : ℚ :=
    ∏ ℓ ∈ (Finset.Ico 5 q).filter Nat.Prime, (((ℓ - 2 : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))

  /-- **`TwinFlickerCofactorMask` (`L6` / `C2b`–`C3b` Concrete `Finset ℕ` Cofactor Occupancy `M_ℓ`):**
      Given any surviving prime-cofactor Finset `C_prev` at stage `q` and earlier prime `5 ≤ ℓ < q`,
      counts `M_ℓ = #{p ∈ C_prev | ℓ ∣ semiprimeRailLower q p ∨ ℓ ∣ (semiprimeRailLower q p + 2)}`. -/
  def cofactorMaskForbiddenSet (q ℓ : ℕ) (C_prev : Finset ℕ) : Finset ℕ :=
    C_prev.filter (fun p => ℓ ∣ semiprimeRailLower q p ∨ ℓ ∣ (semiprimeRailLower q p + 2))

  def cofactorMaskSurvivorSet (q ℓ : ℕ) (C_prev : Finset ℕ) : Finset ℕ :=
    C_prev \ cofactorMaskForbiddenSet q ℓ C_prev
  ```
- **Exported Theorems:**
  ```lean
  theorem minFac_ge_five_of_wheel {m : ℕ} (hm : 2 ≤ m)
      (h_mod2 : m % 2 = 1) (h_mod3 : m % 3 = 1 ∨ m % 3 = 2) :
      5 ≤ m.minFac
  theorem reciprocal_segment_reduction_proved
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      (hp5 : 5 ≤ A.p_curr) :
      ReciprocalSegmentReduction A
  theorem counter_case_gap_ge_four_expands_segment
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      (h_gap_ge_four : 4 ≤ A.p_next - A.p_curr) :
      4 * (A.p_curr + A.p_next) ≤ A.p_next * A.p_next - A.p_curr * A.p_curr
  /-- **First-Order Wave-Sum Segment Slot Identity (`Branch • Lean Twin Primes.pdf` pp. 25–28 / `LucasPullbackSquareorialBridge_v1`):** -/
  theorem first_order_wave_sum_twin_slot_identity
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (hp5 : 5 ≤ A.p_curr) :
      A.p_next * A.p_next - A.p_curr * A.p_curr =
        (A.p_curr + A.p_next) + 2 * (∑ m ∈ Finset.Ioo A.p_curr A.p_next, m) ∧
      6 ∣ (A.p_next * A.p_next - A.p_curr * A.p_curr)
  /-- **`U8` / `T4` (`L5`, `Twin-Flicker` §§8–11): Cube-Root Semiprime-Owner Rail `y = q * p`, Unique Mod-3 Orientation & Opposite-Endpoint Dichotomy:** -/
  theorem cube_root_semiprime_rail_and_unique_mod3_orientation
      {q p y z X : ℕ} (hq : Nat.Prime q) (hp : Nat.Prime p) (hq3 : 3 < q) (hqp : q ≤ p) :
      let x := semiprimeRailLower q p
      ((y ≤ X ∧ X < q ^ 3 ∧ q ∣ y ∧ q < y ∧ ∀ ℓ < q, Nat.Prime ℓ → ¬ (ℓ ∣ y)) →
        ∃! p_cof : ℕ, Nat.Prime p_cof ∧ q ≤ p_cof ∧ y = q * p_cof) ∧
      ¬ (3 ∣ x) ∧ ¬ (3 ∣ (x + 2)) ∧
      ((semiprimeRailSideOf q p = .MinusTwo → 3 ∣ (q * p + 2)) ∧
       (semiprimeRailSideOf q p = .PlusTwo → 3 ∣ (q * p - 2))) ∧
      ((2 ≤ z ∧ z ≤ X ∧ X < q ^ 3 ∧ ∀ ℓ < q, Nat.Prime ℓ → ¬ (ℓ ∣ z)) →
        Nat.Prime z ∨ ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ q ≤ q₁ ∧ q₁ ≤ q₂ ∧ z = q₁ * q₂)
  /-- **`U9` (`L6`, `Twin-Flicker` §13, `C4` Inverse Phase): Single Forbidden Nonzero Cofactor Residue `p ≡ ±2q⁻¹ (mod ℓ)` per Earlier Prime `5 ≤ ℓ < q`:** -/
  theorem earlier_prime_single_forbidden_cofactor_residue
      {ℓ q : ℕ} (hℓ : Nat.Prime ℓ) (hq : Nat.Prime q) (hℓ5 : 5 ≤ ℓ) (hℓq : ℓ < q) :
      Nat.Coprime q ℓ ∧
      (∃! r_minus : ℕ, r_minus ∈ Finset.Ico 1 ℓ ∧
        ∀ p : ℕ, 1 ≤ p → (ℓ ∣ (q * p - 2) ↔ p % ℓ = r_minus)) ∧
      (∃! r_plus : ℕ, r_plus ∈ Finset.Ico 1 ℓ ∧
        ∀ p : ℕ, (ℓ ∣ (q * p + 2) ↔ p % ℓ = r_plus)) ∧
      ((Finset.Ico 1 ℓ).card - 1 = ℓ - 2)
  /-- **`U10` / `T5` (`L6`, `R8 Fix2` `t5_signed_local` & `t5_cumulative_stage`, `Twin-Flicker` §§16–19): Exact `J_ℓ` / `E_k` Recurrences & `ℚ` Flicker Split:** -/
  theorem t5_signed_local_cumulative_and_flicker_decomposition
      {ℓ C_before C_after M_ℓ B_old A_old C_0 S_q q R_q C_q : ℕ}
      (h_mask : C_after + M_ℓ = C_before) (hℓ2 : 2 ≤ ℓ) :
      ((ℓ - 1 : ℕ) : ℤ) * (C_after : ℤ) - ((ℓ - 2 : ℕ) : ℤ) * (C_before : ℤ) =
        t5LocalDiscrepancyInt ℓ C_before M_ℓ ∧
      t5CumulativeDiscrepancyInt ((ℓ - 1) * B_old) C_after ((ℓ - 2) * A_old) C_0 =
        ((ℓ - 2 : ℕ) : ℤ) * t5CumulativeDiscrepancyInt B_old C_before A_old C_0 +
        (B_old : ℤ) * t5LocalDiscrepancyInt ℓ C_before M_ℓ ∧
      2 * (S_q : ℚ) - (q : ℚ) * (R_q : ℚ) =
        (2 * (S_q : ℚ) - (q : ℚ) * (C_q : ℚ) * completeCofactorCapacityQ q) -
        (q : ℚ) * ((R_q : ℚ) - (C_q : ℚ) * completeCofactorCapacityQ q)
  /-- **Concrete `Finset ℕ` `TwinFlickerCofactorMask` Partition & Local `J_ℓ` Realization (`Path B` Gate `L6`):** -/
  theorem cofactorMask_finset_partition_and_local_J (q ℓ : ℕ) (C_prev : Finset ℕ) (hℓ2 : 2 ≤ ℓ) :
      let M_set := cofactorMaskForbiddenSet q ℓ C_prev
      let C_next := cofactorMaskSurvivorSet q ℓ C_prev
      C_next.card + M_set.card = C_prev.card ∧
      ((ℓ - 1 : ℕ) : ℤ) * (C_next.card : ℤ) - ((ℓ - 2 : ℕ) : ℤ) * (C_prev.card : ℤ) =
        t5LocalDiscrepancyInt ℓ C_prev.card M_set.card
  /-- **`U5` (`L7`): Next-Prime Factorial Proper First-Owner & Prime-Successor `Γ` Conservation:** -/
  theorem nextPrime_factorial_proper_first_owner_and_successor_gamma
      {N q j u : ℕ} (hN3 : 3 ≤ N)
      (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q) :
      let A := Nat.factorial N
      (Nat.Coprime (j * A + u) A → q ∣ (j * A + u) → q < j * A + u → (j * A + u).minFac = q) ∧
      (Nat.Prime (N + 1) →
        Nat.factorial (N + 1) / PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo (N + 1) =
        Nat.factorial N / PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo N)
  ```

---

## `#117` — `TwinPrimes.TwinMod24ParityExclusion`
- **Live Module:** [TwinMod24ParityExclusion.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinMod24ParityExclusion.lean)
- **Quarantine Status:** `Parked Discrete Extension (quarantined_rc: false)`
- **Allowed Source Provenance:** [TP-CC.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TP-CC.pdf) §4 + **Proof Strategy `U6` (Mod-3, Mod-4 & Mod-12 Twin-Center Laws, `W ≡ 2 mod 4` Odd-`Γ` Swap vs. Even-`Γ` Block Balance)**.
- **Exact Module Header:**
  ```lean
  module

  public import TwinPrimes.TwinReciprocalSegmentReduction
  public import LimitsAndBounds.UniversalModularRestrictions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.TwinPrimes.TwinMod24ParityExclusion

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  /-- **Lower-Rail PseudoSquare Polarity Immunity Theorem (`TP-CC.pdf` §4):**
      `6k - 1` is never a square at any scale `k ≥ 1`, permanently excluding all Chain-2 PseudoSquares (`SQ_A`, `SQ_B`, `SQ_SQ`). -/
  theorem twin_minus_never_square {k T : ℕ} (hk : 1 ≤ k) :
      TwinWaveFunctions.TwinMinus k ≠ T * T
  theorem twin_minus_chain2_pseudoSquare_immune {k : ℕ} (hk : 1 ≤ k) :
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf (TwinWaveFunctions.TwinMinus k) ≠ .PS_SQ
  /-- **`v1.5.5` Carrier Continuity: Modulated Lower-Rail `6k - 1` `.PS_SQ` Polarity Immunity (`decodeFTDMSample`):** -/
  theorem twinModulated_lower_6k_sub_1_pseudoSq_immune {A k : ℕ} (hk : 1 ≤ k) :
      let s := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample A (TwinWaveFunctions.TwinMinus k)
      s.pseudo9 ≠ .PS_SQ ∧ (s.mod12Rail = some .R5 ∨ s.mod12Rail = some .R11)
  /-- **Mod-24 Upper-Rail Square Confinement:** any square `T * T` landing on `6k + 1` forces `k % 4 = 0` (`24 ∣ 6k`). -/
  theorem twin_plus_square_forces_four_dvd_k {k T : ℕ}
      (h_eq : TwinWaveFunctions.TwinPlus k = T * T) :
      4 ∣ k ∧ (T * T) % 24 = 1
  /-- **Strict First-Wave-Segment Pure-Square (`SQ_A`) Extinction (`TP-CC.pdf` §4):** -/
  theorem strict_first_segment_no_prime_squares
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) {k q : ℕ}
      (hk_seg : TwinWaveFunctions.InFirstWaveSegment A k) (hq : Nat.Prime q) :
      TwinWaveFunctions.TwinMinus k ≠ q * q ∧ TwinWaveFunctions.TwinPlus k ≠ q * q
  /-- **`U6` (`Proof Strategy` §3): Mod-3, Mod-4 & Mod-12 Twin-Center Laws and Odd-`Γ` Swap vs. Even-`Γ` Structural Balance:** -/
  theorem twin_center_mod4_mod12_and_even_gamma_balance
      {p P Γ j u : ℕ} (hp3 : 3 < p) (htwin : TwinWaveFunctions.TwinAt p)
      (hP3 : 3 ≤ P) (hΓ1 : 1 ≤ Γ) :
      let W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo P
      let B := Γ * W
      let m_j := TwinWaveFunctions.twinWaveLower B j u + 1
      let m_next := TwinWaveFunctions.twinWaveLower B (j + 1) u + 1
      p % 6 = 5 ∧ (p + 1) % 6 = 0 ∧ ((p + 1) % 12 = 0 ∨ (p + 1) % 12 = 6) ∧
      ((p + 1) % 4 = 0 ↔ (p % 4 = 3 ∧ (p + 2) % 4 = 1)) ∧
      ((p + 1) % 4 = 2 ↔ (p % 4 = 1 ∧ (p + 2) % 4 = 3)) ∧
      W % 4 = 2 ∧
      (Γ % 2 = 1 → m_next % 4 = (m_j + 2) % 4) ∧
      (2 ∣ Γ →
        m_next % 4 = m_j % 4 ∧
        ((Finset.range B).filter (fun x => TwinWaveFunctions.StructuralAt W x ∧ (x + 1) % 4 = 0)).card =
          (Γ / 2) * (TwinWaveFunctions.pairedPrefixAdmissibleSlots W).card ∧
        ((Finset.range B).filter (fun x => TwinWaveFunctions.StructuralAt W x ∧ (x + 1) % 4 = 2)).card =
          (Γ / 2) * (TwinWaveFunctions.pairedPrefixAdmissibleSlots W).card)
  ```

---

## `#118` — `TwinPrimes.TwinSegmentRelayAndBisection`
- **Live Module:** [TwinSegmentRelayAndBisection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinSegmentRelayAndBisection.lean)
- **Quarantine Status:** `Parked Discrete Extension (quarantined_rc: false)`
- **Allowed Source Provenance:** [TP-CC.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TP-CC.pdf) §§6–7 + **Proof Strategy `U7`, `U11` (`RETURN-TRANSFER`), & `U12` (`R8_FormalBridge.lean` Fix2 Host-Validated Candidate Partition & Conditional All-`H` Twin Bridge; `Path B` `L4`, `L8`–`L10`)**.
- **Exact Module Header:**
  ```lean
  module

  public import TwinPrimes.TwinMod24ParityExclusion
  public import Operations.OMC.QuotientWaveShearCRT
  public import Operations.OvercomingSelbergParity
  public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection

  set_option autoImplicit false

  namespace ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection

  @[expose] public section
  ```
- **Exported Definitions & Types:**
  ```lean
  def FlickerWindowSurvival
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (K0 : ℕ) : Prop :=
    ∃ k : ℕ, K0 ≤ k ∧ TwinWaveFunctions.InFirstWaveSegment A k ∧
      ¬ TwinWaveFunctions.ObstructedByActiveWave A.p_curr k

  /-- **`R8_FormalBridge.lean` Fix2 (`U7`, `U12`, `L4`, `L9`): Finite Structural `Candidates`, `Survivors` & `Failed` Sets:** -/
  def twinCandidates (W lo hi : ℕ) : Finset ℕ :=
    (Finset.Icc lo hi).filter (TwinWaveFunctions.StructuralAt W)

  noncomputable def twinSurvivors (W lo hi : ℕ) : Finset ℕ :=
    (twinCandidates W lo hi).filter TwinWaveFunctions.TwinAt

  noncomputable def twinFailed (W lo hi : ℕ) : Finset ℕ :=
    (twinCandidates W lo hi).filter (fun p => ¬ TwinWaveFunctions.TwinAt p)

  /-- **Rescued Stage-`s` Bilateral Twin Coset (`Branch • Lean Twin Primes.pdf` pp. 9, 17–18):** -/
  def inBilateralTwinStageCoset (s k : ℕ) : Prop :=
    FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (TwinWaveFunctions.TwinMinus k) ∧
    FlickerWaveform.NumberLine_ObstructionDensity_Bisection.inStageCoset s (TwinWaveFunctions.TwinPlus k)

  /-- **Stage-`s` Bisected M6.4 Conservation & Origin-Collimation Split Ledger (`TP-CC.pdf` §6):** -/
  structure BilateralTwinBisectionLedger
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (K0 s : ℕ) where
    supply_As : ℕ
    T_minus_QS : ℕ
    T_plus_QS : ℕ
    J_both : ℕ
    twinWinners : ℕ
    rawActiveStrikes : ℕ
    wastedOnWheel_s : ℕ
    higherOmegaOverlap : ℕ
    h_m64_conservation :
      twinWinners + T_minus_QS + T_plus_QS = supply_As + J_both
    h_collimation_split :
      rawActiveStrikes = wastedOnWheel_s + T_minus_QS + T_plus_QS + higherOmegaOverlap
    h_witness_of_pos :
      1 ≤ twinWinners → FlickerWindowSurvival A K0

  /-- **5-Window Sliding Matched-Filter Sub-Corridor Witness (`TP-CC.pdf` §6):** -/
  structure FiveWindowMatchedFilterWitness
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (K0 s : ℕ) where
    W0 : BilateralTwinBisectionLedger A K0 s
    W1 : BilateralTwinBisectionLedger A K0 s
    W2 : BilateralTwinBisectionLedger A K0 s
    W3 : BilateralTwinBisectionLedger A K0 s
    W4 : BilateralTwinBisectionLedger A K0 s
    h_any_window_margin :
      (W0.T_minus_QS + W0.T_plus_QS < W0.supply_As + W0.J_both) ∨
      (W1.T_minus_QS + W1.T_plus_QS < W1.supply_As + W1.J_both) ∨
      (W2.T_minus_QS + W2.T_plus_QS < W2.supply_As + W2.J_both) ∨
      (W3.T_minus_QS + W3.T_plus_QS < W3.supply_As + W3.J_both) ∨
      (W4.T_minus_QS + W4.T_plus_QS < W4.supply_As + W4.J_both)
  ```
- **Exported Theorems:**
  ```lean
  theorem flicker_survival_of_quotient_shear_margin
      {A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor} {K0 s : ℕ}
      (L : BilateralTwinBisectionLedger A K0 s)
      (h_qs_margin : L.T_minus_QS + L.T_plus_QS < L.supply_As + L.J_both) :
      FlickerWindowSurvival A K0
  theorem flicker_survival_of_collimation_waste_margin
      {A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor} {K0 s : ℕ}
      (L : BilateralTwinBisectionLedger A K0 s)
      (h_col_margin :
        L.rawActiveStrikes < L.supply_As + L.wastedOnWheel_s + L.J_both + L.higherOmegaOverlap) :
      FlickerWindowSurvival A K0
  theorem flicker_survival_of_five_window_filter
      {A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor} {K0 s : ℕ}
      (F : FiveWindowMatchedFilterWitness A K0 s) :
      FlickerWindowSurvival A K0
  /-- **Stage-`s` First-Segment Composite-Square Extinction (`Branch • Lean Twin Primes.pdf` p. 25):** -/
  theorem stage_bisected_first_segment_zero_pseudoSquares
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) {s k : ℕ}
      (hs1 : 1 ≤ s) (hk_seg : TwinWaveFunctions.InFirstWaveSegment A k)
      (h_sub_sq4 : A.p_next ≤ (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime s) ^ 2)
      (h_coset : inBilateralTwinStageCoset s k) :
      ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPseudoSquare (TwinWaveFunctions.TwinMinus k) ∧
      ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPseudoSquare (TwinWaveFunctions.TwinPlus k)
  /-- **Bilateral Power-Free Twin Lane Immunity (`Branch • Lean Twin Primes.pdf` pp. 9, 18):** -/
  theorem twin_powerFree_lanes_zero_pseudoSquare_and_pureCube
      {W k : ℕ} (hW : 2 ≤ W) (hk : 1 ≤ k)
      (hcop : TwinWaveFunctions.StructuralAt W (TwinWaveFunctions.TwinMinus k))
      (hm_pf : TwinWaveFunctions.TwinMinus k % W ∉ Topologies.ModularSignatures.unitQuadraticResidues W ∧
               TwinWaveFunctions.TwinMinus k % W ∉ Topologies.ModularSignatures.unitCubicResidues W)
      (hp_pf : TwinWaveFunctions.TwinPlus k % W ∉ Topologies.ModularSignatures.unitQuadraticResidues W ∧
               TwinWaveFunctions.TwinPlus k % W ∉ Topologies.ModularSignatures.unitCubicResidues W) :
      ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPseudoSquare (TwinWaveFunctions.TwinMinus k) ∧
      ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPseudoSquare (TwinWaveFunctions.TwinPlus k) ∧
      ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPureCubeTower (TwinWaveFunctions.TwinMinus k) ∧
      ¬ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.isPureCubeTower (TwinWaveFunctions.TwinPlus k)
  /-- **`U11` (`RETURN-TRANSFER`) & `U12` (`R8_FormalBridge.lean` Fix2): Candidate Partition, Selected-Mask Residual Transfer & Strict-Loss Implication:** -/
  theorem r8_candidates_partition_strict_loss_and_return_transfer
      {W B lo hi j : ℕ} (Q : Finset ℕ) (hq_ndvd : ∀ q ∈ Q, ¬ (q ∣ B)) :
      let L_Q := ∏ q ∈ Q, q
      let rawUnstruck := fun idx : ℕ => (Finset.range B).filter (fun u =>
        TwinWaveFunctions.StructuralAt W u ∧
        ∀ q ∈ Q, ¬ (q ∣ TwinWaveFunctions.twinWaveLower B idx u) ∧ ¬ (q ∣ TwinWaveFunctions.twinWaveUpper B idx u))
      let S_j := (rawUnstruck j).filter (fun u => TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B j u))
      let H_j := (rawUnstruck j).filter (fun u => ¬ TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B j u))
      let S_ret := (rawUnstruck (j + L_Q)).filter (fun u => TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B (j + L_Q) u))
      let H_ret := (rawUnstruck (j + L_Q)).filter (fun u => ¬ TwinWaveFunctions.TwinAt (TwinWaveFunctions.twinWaveLower B (j + L_Q) u))
      Disjoint (twinSurvivors W lo hi) (twinFailed W lo hi) ∧
      twinSurvivors W lo hi ∪ twinFailed W lo hi = twinCandidates W lo hi ∧
      (twinCandidates W lo hi).card = (twinSurvivors W lo hi).card + (twinFailed W lo hi).card ∧
      ((twinFailed W lo hi).card < (twinCandidates W lo hi).card →
        ∃ p ∈ twinCandidates W lo hi, TwinWaveFunctions.TwinAt p) ∧
      rawUnstruck (j + L_Q) = rawUnstruck j ∧
      S_ret.card + H_ret.card = S_j.card + H_j.card ∧
      ((S_ret.card : ℤ) - (S_j.card : ℤ) = (H_j.card : ℤ) - (H_ret.card : ℤ))
  /-- **`K09-008` Arbitrary-Candidate Twin Multiplicity Balance (`|S| + Q_S = |Z_S| + I_S` & `C_S < |S| ↔ Z_S.Nonempty`):**
      For any finite candidate start set `S` and finite stage alphabet `J` (`m_J(x) = #{q ∈ J | (q ∣ x ∧ q < x) ∨ (q ∣ (x+2) ∧ q < x+2)}`),
      `S.card + ∑_{x ∈ S} (m_J x - 1) = (S.filter (m_J · = 0)).card + ∑_{x ∈ S} m_J x` with zero truncation error! -/
  theorem arbitrary_twin_candidate_multiplicity_balance (S J : Finset ℕ) :
      let mOf := fun x : ℕ => (J.filter (fun q => (q ∣ x ∧ q < x) ∨ (q ∣ (x + 2) ∧ q < x + 2))).card
      let Z_S := S.filter (fun x => mOf x = 0)
      let I_S := ∑ x ∈ S, mOf x
      let Q_S := ∑ x ∈ S, (mOf x - 1)
      let C_S := I_S - Q_S
      Q_S ≤ I_S ∧
      S.card + Q_S = Z_S.card + I_S ∧
      C_S + Z_S.card = S.card ∧
      (C_S < S.card ↔ Z_S.Nonempty)
  /-- **`U12` (`R8_FormalBridge.lean` Fix2, `L8`–`L10`): Host-Validated Conditional All-`H` Twin-Prime Bridge (Generalized to Growing Support `W_fn H`):** -/
  theorem allH_twin_of_independent_unique_loss_bound
      {W_fn lower upper bound : ℕ → ℕ}
      (hBeyond : ∀ H : ℕ, H < lower H)
      (hUpper : ∀ H : ℕ, (twinFailed (W_fn H) (lower H) (upper H)).card ≤ bound H)
      (hStrict : ∀ H : ℕ, bound H < (twinCandidates (W_fn H) (lower H) (upper H)).card) :
      ∀ H : ℕ, ∃ p : ℕ, H < p ∧
        p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
        (p + 2) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier
  theorem counter_case_refuted_at_segment
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      (hp5 : 5 ≤ A.p_curr) (K0 : ℕ)
      (h_flicker : FlickerWindowSurvival A K0)
      (h_counter_case : ∀ k : ℕ, K0 ≤ k → ¬ TwinWaveFunctions.IsTwinPrimeSlot k) :
      False
  theorem unbounded_twin_primes_from_bisected_collimation
      (h_ledger_family :
        ∀ K0 : ℕ, ∃ (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
          (_hp5 : 5 ≤ A.p_curr) (s : ℕ) (L : BilateralTwinBisectionLedger A K0 s),
          L.rawActiveStrikes <
            L.supply_As + L.wastedOnWheel_s + L.J_both + L.higherOmegaOverlap) :
      ∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ TwinWaveFunctions.IsTwinPrimeSlot k
  ```
