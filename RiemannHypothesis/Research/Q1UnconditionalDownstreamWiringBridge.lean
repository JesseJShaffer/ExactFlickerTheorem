module

public import RiemannHypothesis.Research.DeuringHeilbronnToTwinGate4Bridge
public import RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
public import RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
public import RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine
public import RiemannHypothesis.Research.TatuzawaAndSiegelGlobalTheorem
public import RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
public import RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
public import RiemannHypothesis.Research.ZeroCountingSmoothedToLegendreBridge
public import RiemannHypothesis.Research.ZetaZeroFreeStrip
public import RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
public import RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
public import RiemannHypothesis.Research.HemisphereZeroDensityShellEngine
public import RiemannHypothesis.Research.AbelSummationGrowthEngine
public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Q1UnconditionalDownstreamWiringBridge

open Complex Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
open ExactFlickerTheorem.RiemannHypothesis.Research.TatuzawaAndSiegelGlobalTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnToTwinGate4Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityShellEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
open ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingSmoothedToLegendreBridge
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
open ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld
open ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection

@[expose] public section

/-!
# `GRH58c` — Q1 Unconditional Downstream Wiring Bridge

Unconditional downstream closure wiring `GRH57a` / `GRH57b` (`TatuzawaAndSiegelGlobalTheorem`,
`UnconditionalDeuringHeilbronnDischargeEngine`) and `GRH38` (`1/3698`, `1/5200`) into:
1. `unconditional_deuringHeilbronn_twin_gate4_siegel_character_dichotomy`: discharges `(C)` and
   `(hDH)` in `GRH38`'s Twin Gate 4 ↔ Deuring–Heilbronn dichotomy via `dhContractUnconditional`.
2. `unconditional_allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge`: discharges `(C)` and
   `(hDH)` in `GRH43b`'s all-`k` circle switch ↔ Deuring–Heilbronn hemisphere bridge.
3. `dhContractUnconditional_explicit_crossover_receipts`: instantiates
   `smoothed_kernel_deuring_heilbronn_repels_past_page` with `dhContractUnconditional`, certifies
   explicit `r_DH > r_Page` crossover receipts (`ε ≤ 2 * 10^{-18}`), `> 720×` / `> 800×`
   widening at `ε = 10^{-35}` / `10^{-50}`, `1/45` saturation at `Q = 2`, and strict dominance over
   `dhContractBC10e`.
4. `unconditional_real_char_full_south_pole_ball_tatuzawa_and_siegel`: combines `GRH24` with
   `GRH57a` to yield an unconditional full open `#085` South-Pole ball for every real primitive `χ`
   (effective Tatuzawa ball off at most one global `(q₀, χ₀)`, and zero-exception Siegel ball).
5. `grh38_tight_3698_crescent_zero_exclusion_and_damping`: upgrades `GRH28`'s `1/8000` / `1/9000`
   crescent and damping bounds to `GRH38`'s `1/3698` strip / `1/5200` South-Pole ball and wires
   into `fejerZeroShellSum` and `finiteZeroShellSum` filter invariance.
-/

-- ============================================================================
-- SECTION 1: UNCONDITIONAL GRH38 & GRH43b CONTRACT DISCHARGE
-- ============================================================================

/-- **Theorem 1 (`GRH58c.1`): Unconditional `GRH38` Twin-Gate-4 ↔ Deuring–Heilbronn Dichotomy:**
    Discharges `(C : DeuringHeilbronnStripContract)` and `(hDH : DeuringHeilbronnStripHypothesis C Q χ₁ β₁)`
    via `dhContractUnconditional` and `unconditional_deuring_heilbronn_strip_hypothesis`. -/
theorem unconditional_deuringHeilbronn_twin_gate4_siegel_character_dichotomy
    {Q N₁ : ℕ} [NeZero N₁] (hQ : 2 ≤ Q)
    (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q) {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) {β₁ : ℝ} (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₁_page : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁)
    {D step b₁ b₂ L m : ℕ} {χT : ℕ → ℤ} (Q_sel Q₂ : Finset ℕ)
    (hχT : IsPrimeQuadChar D χT) (hD7 : 7 ≤ D) (hD34 : χT (D - 1) = -1)
    (hb : b₁ ≤ b₂) (hcop_sD : Nat.Coprime step D) (hgap_D : ¬ (D ∣ (b₂ - b₁)))
    (hdisj : Disjoint Q_sel Q₂) (hD_sel : D ∉ Q_sel) (hD_Q₂ : D ∉ Q₂)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQ₂ : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) ∧
      ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) q d = 4) :
    let ε : ℝ := (1 - β₁) * Real.log (4 * (Q : ℝ))
    let r_Page : ℝ := 1 / (18732 * Real.log (4 * (Q : ℝ)))
    let r_DH : ℝ := max r_Page (dhWidth dhContractUnconditional ε Q)
    let P₁ := D * ∏ q ∈ Q_sel, q
    let P₂ := ∏ q ∈ Q₂, q
    let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let S_live := charFTDMLiveChannels D χT Q_sel step b₁ b₂
    let f₁ : ℕ → ℕ := fun r =>
      (if χT (step * r + b₁) = -1 ∧ χT (step * r + b₂) = -1 then 1 else 0) *
        harmonicBothOpenInd Q_sel step b₁ b₂ r
    let S_zero := (Finset.range (P₁ * P₂)).filter (fun a =>
      slidingWindowCount (P₁ * P₂) L (fun j => f₁ j * harmonicBothOpenInd Q₂ step b₁ b₂ j) a = 0)
    ((∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
      ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
      (ε < dhContractUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractUnconditional.c₁) →
        r_Page < dhContractUnconditional.δ_abs → r_Page < r_DH)) ∧
    (4 * (S_live.card : ℤ) = ((D : ℤ) - 3) * ((∏ q ∈ Q_sel, (q - 2) : ℕ) : ℤ) ∧
      (L = m * P₁ → P₂ ^ (m * S_live.card) * S_zero.card ≤ P₁ * P₂ * (P₂ - Tw₂) ^ (m * S_live.card))) :=
  deuringHeilbronn_twin_gate4_siegel_character_dichotomy
    dhContractUnconditional hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero hβ₁_page
    (unconditional_deuring_heilbronn_strip_hypothesis hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero)
    Q_sel Q₂ hχT hD7 hD34 hb hcop_sD hgap_D hdisj hD_sel hD_Q₂ hQsel hQ₂

/-- **Theorem 2 (`GRH58c.2`): Unconditional `GRH43b` All-`k` Circle Switch ↔ Deuring–Heilbronn Hemisphere Bridge:**
    Discharges `(C : DeuringHeilbronnStripContract)` and `(hDH : DeuringHeilbronnStripHypothesis C Q χ₁ β₁)`
    via `dhContractUnconditional` and `unconditional_deuring_heilbronn_strip_hypothesis`. -/
theorem unconditional_allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge
    {Q N₁ : ℕ} [NeZero N₁] (hQ : 2 ≤ Q)
    (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q) {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) {β₁ : ℝ} (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₁_page : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁) :
    (∀ {k t_wave r_slot : ℕ}, 1 ≤ k → 1 ≤ t_wave →
      Complex.normSq (kRootTowerGridLift k t_wave r_slot - ((k : ℂ) - 1)) = (k : ℝ) ^ 2 ∧
      mobiusUnitInversionInv (kRootTowerGridLift k t_wave r_slot) =
        (1 / (2 * (k : ℂ))) + Complex.I * ((r_slot : ℂ) / (2 * (k : ℂ) * (t_wave : ℂ)))) ∧
    (∀ {t_wave r_slot : ℕ}, 1 ≤ t_wave →
      (mobiusUnitInversionInv (kRootTowerGridLift 1 t_wave r_slot)).re = 1 / 2) ∧
    (let ε : ℝ := (1 - β₁) * Real.log (4 * (Q : ℝ))
     let r_Page : ℝ := 1 / (18732 * Real.log (4 * (Q : ℝ)))
     let r_DH : ℝ := max r_Page (dhWidth dhContractUnconditional ε Q)
     (∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
       χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
       ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
     (ε < dhContractUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractUnconditional.c₁) →
       r_Page < dhContractUnconditional.δ_abs → r_Page < r_DH)) :=
  allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge
    dhContractUnconditional hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero hβ₁_page
    (unconditional_deuring_heilbronn_strip_hypothesis hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero)

-- ============================================================================
-- SECTION 2: EXPLICIT CROSSOVER RECEIPTS FOR `dhContractUnconditional`
-- ============================================================================

/-- **Theorem 3 (`GRH58c.3`): Explicit Crossover Receipts & `BC10e` Dominance for `dhContractUnconditional`:**
    1. Instantiates `smoothed_kernel_deuring_heilbronn_repels_past_page` on `dhContractUnconditional`.
    2. Certifies that for all `0 < ε ≤ 2 / 10^18`, `dhContractUnconditional` strictly beats both
       Page `1/383` and `#085` `r_Page(Q)` across every `Q ≥ 2` (`r_Page < dhWidth < r_DH`).
    3. Verifies `> 720×` (`ε = 10^{-35}`) and `> 800×` (`ε = 10^{-50}`) widening over `r_Page(Q)` for
       all `Q ≥ 2`, plus saturation at `δ_abs = 1 / 45` when `Q = 2, ε = 10^{-50}`.
    4. Proves `dhWidth dhContractBC10e ε Q < dhWidth dhContractUnconditional ε Q` for every
       `Q ≥ 2` and `0 < ε < dhContractUnconditional.c₂`. -/
theorem dhContractUnconditional_explicit_crossover_receipts :
    (∀ {Q : ℕ}, 2 ≤ Q → ∀ {ε : ℝ}, 0 < ε →
      (4 ≤ Q → ε < dhContractUnconditional.c₂ * Real.exp (-(1 / 383 : ℝ) / dhContractUnconditional.c₁) →
        (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) < dhContractUnconditional.δ_abs →
        (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) < dhWidth dhContractUnconditional ε Q) ∧
      (ε < dhContractUnconditional.c₂ * Real.exp (-(1 / 255 : ℝ) / dhContractUnconditional.c₁) →
        (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) < dhContractUnconditional.δ_abs →
        (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) < dhWidth dhContractUnconditional ε Q) ∧
      (ε < dhContractUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractUnconditional.c₁) →
        1 / (18732 * Real.log (4 * (Q : ℝ))) < dhContractUnconditional.δ_abs →
        1 / (18732 * Real.log (4 * (Q : ℝ))) < dhWidth dhContractUnconditional ε Q ∧
        1 / (18732 * Real.log (4 * (Q : ℝ))) <
          max (1 / (18732 * Real.log (4 * (Q : ℝ)))) (dhWidth dhContractUnconditional ε Q))) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 2 / 10 ^ 18 →
      (1 / 383 : ℝ) < dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ε) ∧
      (1 / 18732 : ℝ) < dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ε) ∧
      ∀ Q : ℕ, 2 ≤ Q →
        1 / (18732 * Real.log (4 * (Q : ℝ))) < dhWidth dhContractUnconditional ε Q ∧
        1 / (18732 * Real.log (4 * (Q : ℝ))) <
          max (1 / (18732 * Real.log (4 * (Q : ℝ)))) (dhWidth dhContractUnconditional ε Q)) ∧
    ((720 : ℝ) * (1 / 18732 : ℝ) <
        dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-35 : ℤ))) ∧
     (900 : ℝ) * (1 / 18732 : ℝ) <
        dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-50 : ℤ)))) ∧
    (∀ Q : ℕ, 2 ≤ Q →
      (720 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) <
        dhWidth dhContractUnconditional ((10 : ℝ) ^ (-35 : ℤ)) Q ∧
      (800 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) <
        dhWidth dhContractUnconditional ((10 : ℝ) ^ (-50 : ℤ)) Q) ∧
    (dhWidth dhContractUnconditional ((10 : ℝ) ^ (-50 : ℤ)) 2 = 1 / 45) ∧
    (dhContractBC10e.c₁ < dhContractUnconditional.c₁ ∧
     dhContractBC10e.c₂ < dhContractUnconditional.c₂ ∧
     dhContractBC10e.δ_abs < dhContractUnconditional.δ_abs ∧
     ∀ Q : ℕ, 2 ≤ Q → ∀ ε : ℝ, 0 < ε → ε < dhContractUnconditional.c₂ →
       dhWidth dhContractBC10e ε Q < dhWidth dhContractUnconditional ε Q) := by
  have he_lt : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog_ge_pow : ∀ (x : ℝ) (n : ℕ), (68 / 25 : ℝ) ^ n < x → (n : ℝ) < Real.log x := by
    intro x n hx
    have hexp_lt : Real.exp (n : ℝ) < x := calc
      Real.exp (n : ℝ) = Real.exp ((n : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ n := Real.exp_natCast_mul _ _
      _ ≤ (68 / 25 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) he_lt.le n
      _ < x := hx
    exact (Real.log_exp (n : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp_lt)
  have hlog_gt2_of : ∀ Q : ℕ, 2 ≤ Q → (2 : ℝ) < Real.log (4 * (Q : ℝ)) := by
    intro Q hQ
    have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hexp2 : Real.exp 2 < 4 * (Q : ℝ) := calc
      Real.exp 2 = Real.exp ((2 : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ 2 := Real.exp_natCast_mul _ _
      _ ≤ (68 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) he_lt.le 2
      _ < 8 := by norm_num
      _ ≤ 4 * (Q : ℝ) := by linarith
    exact (Real.log_exp (2 : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp2)
  have h40 : (68 / 25 : ℝ) ^ 40 < dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-35 : ℤ)) := by
    dsimp only [dhContractUnconditional]; norm_num
  have h50 : (68 / 25 : ℝ) ^ 50 < dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-50 : ℤ)) := by
    dsimp only [dhContractUnconditional]; norm_num
  have hl40 : (40 : ℝ) < Real.log (dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-35 : ℤ))) := by
    simpa using hlog_ge_pow _ 40 h40
  have hl50 : (50 : ℝ) < Real.log (dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-50 : ℤ))) := by
    simpa using hlog_ge_pow _ 50 h50
  have hrec35 : (720 : ℝ) * (1 / 18732 : ℝ) <
      dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-35 : ℤ))) := by
    dsimp only [dhContractUnconditional] at hl40 ⊢; linarith
  have hrec50 : (900 : ℝ) * (1 / 18732 : ℝ) <
      dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-50 : ℤ))) := by
    dsimp only [dhContractUnconditional] at hl50 ⊢; linarith
  refine ⟨?_, ?_, ⟨hrec35, hrec50⟩, ?_, ?_, ?_⟩
  · intro Q hQ ε hε
    have hrep := smoothed_kernel_deuring_heilbronn_repels_past_page dhContractUnconditional hQ hε
    exact ⟨hrep.1, hrep.2.1, fun hε_lt hδ_gt =>
      ⟨hrep.2.2 hε_lt hδ_gt, lt_of_lt_of_le (hrep.2.2 hε_lt hδ_gt) (le_max_right _ _)⟩⟩
  · intro ε hε_pos hε_le
    have hpow3 : (68 / 25 : ℝ) ^ 3 < dhContractUnconditional.c₂ / ε := by
      have hnum : (68 / 25 : ℝ) ^ 3 < (1 / (2 * 10 ^ 16) : ℝ) / (2 / 10 ^ 18) := by norm_num
      dsimp only [dhContractUnconditional]
      exact hnum.trans_le (div_le_div_of_nonneg_left (by positivity) hε_pos hε_le)
    have hl3 : (3 : ℝ) < Real.log (dhContractUnconditional.c₂ / ε) := by
      simpa using hlog_ge_pow _ 3 hpow3
    have h383 : (1 / 383 : ℝ) < dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ε) := by
      dsimp only [dhContractUnconditional] at *; linarith
    have h18732 : (1 / 18732 : ℝ) < dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ε) :=
      lt_trans (by norm_num) h383
    refine ⟨h383, h18732, fun Q hQ => ?_⟩
    have hlog_gt2 := hlog_gt2_of Q hQ
    have hlog_pos : 0 < Real.log (4 * (Q : ℝ)) := by linarith
    have hcap : 1 / (18732 * Real.log (4 * (Q : ℝ))) < dhContractUnconditional.δ_abs := by
      dsimp only [dhContractUnconditional]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hdiv : 1 / (18732 * Real.log (4 * (Q : ℝ))) <
        (dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ε)) / Real.log (4 * (Q : ℝ)) := by
      rw [show (1 : ℝ) / (18732 * Real.log (4 * (Q : ℝ))) = (1 / 18732 : ℝ) / Real.log (4 * (Q : ℝ)) by ring]
      exact div_lt_div_of_pos_right h18732 hlog_pos
    have hdh : 1 / (18732 * Real.log (4 * (Q : ℝ))) < dhWidth dhContractUnconditional ε Q := lt_min hcap hdiv
    exact ⟨hdh, lt_of_lt_of_le hdh (le_max_right _ _)⟩
  · intro Q hQ
    have hlog_gt2 := hlog_gt2_of Q hQ
    have hlog_pos : 0 < Real.log (4 * (Q : ℝ)) := by linarith
    have hcap720 : (720 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) < dhContractUnconditional.δ_abs := by
      rw [show dhContractUnconditional.δ_abs = (1 / 45 : ℝ) from rfl,
        show (720 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) =
          (720 / 18732 : ℝ) / Real.log (4 * (Q : ℝ)) by ring, div_lt_iff₀ hlog_pos]
      linarith
    have hcap800 : (800 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) < dhContractUnconditional.δ_abs := by
      rw [show dhContractUnconditional.δ_abs = (1 / 45 : ℝ) from rfl,
        show (800 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) =
          (800 / 18732 : ℝ) / Real.log (4 * (Q : ℝ)) by ring, div_lt_iff₀ hlog_pos]
      linarith
    have hdiv720 : (720 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) <
        (dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-35 : ℤ)))) /
          Real.log (4 * (Q : ℝ)) := by
      rw [show (720 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) =
        ((720 : ℝ) * (1 / 18732 : ℝ)) / Real.log (4 * (Q : ℝ)) by ring]
      exact div_lt_div_of_pos_right hrec35 hlog_pos
    have hdiv800 : (800 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) <
        (dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ((10 : ℝ) ^ (-50 : ℤ)))) /
          Real.log (4 * (Q : ℝ)) := by
      rw [show (800 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) =
        ((800 : ℝ) * (1 / 18732 : ℝ)) / Real.log (4 * (Q : ℝ)) by ring]
      exact div_lt_div_of_pos_right (lt_trans (by norm_num) hrec50) hlog_pos
    exact ⟨lt_min hcap720 hdiv720, lt_min hcap800 hdiv800⟩
  · have hlog8_pos : 0 < Real.log (4 * (2 : ℝ)) := Real.log_pos (by norm_num)
    have hlog8_lt : Real.log (4 * (2 : ℝ)) < 21 / 10 := by
      have h8 : (4 * (2 : ℝ)) = (2 : ℝ) ^ 3 := by norm_num
      rw [h8, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    dsimp only [dhWidth, dhContractUnconditional] at hl50 ⊢
    refine min_eq_left ?_
    rw [le_div_iff₀ hlog8_pos]
    calc (1 / 45 : ℝ) * Real.log (4 * 2) ≤ (1 / 45 : ℝ) * (21 / 10) := by gcongr
      _ ≤ (1 / 1040 : ℝ) * 50 := by norm_num
      _ ≤ (1 / 1040 : ℝ) * Real.log (1 / (2 * 10 ^ 16) / (10 : ℝ) ^ (-50 : ℤ)) := by gcongr
  · obtain ⟨hc1, hc2, hδ⟩ := dhContractUnconditional_beats_bc10e
    refine ⟨hc1, hc2, hδ, fun Q hQ ε hε_pos hε_lt => ?_⟩
    have hlog4Q_pos : 0 < Real.log (4 * (Q : ℝ)) := by linarith [hlog_gt2_of Q hQ]
    have hlogU_pos : 0 < Real.log (dhContractUnconditional.c₂ / ε) :=
      Real.log_pos ((one_lt_div hε_pos).mpr hε_lt)
    have hdhU_pos : 0 < dhWidth dhContractUnconditional ε Q :=
      lt_min dhContractUnconditional.hδ_pos
        (div_pos (mul_pos dhContractUnconditional.hc₁_pos hlogU_pos) hlog4Q_pos)
    by_cases hbc : ε < dhContractBC10e.c₂
    · have hlogB_pos : 0 < Real.log (dhContractBC10e.c₂ / ε) :=
        Real.log_pos ((one_lt_div hε_pos).mpr hbc)
      have hlog_lt : Real.log (dhContractBC10e.c₂ / ε) < Real.log (dhContractUnconditional.c₂ / ε) :=
        Real.log_lt_log (div_pos dhContractBC10e.hc₂_pos hε_pos) (div_lt_div_of_pos_right hc2 hε_pos)
      have hmul_lt : dhContractBC10e.c₁ * Real.log (dhContractBC10e.c₂ / ε) <
          dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ε) :=
        mul_lt_mul'' hc1 hlog_lt dhContractBC10e.hc₁_pos.le hlogB_pos.le
      have hdiv_lt : (dhContractBC10e.c₁ * Real.log (dhContractBC10e.c₂ / ε)) / Real.log (4 * (Q : ℝ)) <
          (dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ε)) / Real.log (4 * (Q : ℝ)) :=
        div_lt_div_of_pos_right hmul_lt hlog4Q_pos
      exact lt_min ((min_le_left _ _).trans_lt hδ) ((min_le_right _ _).trans_lt hdiv_lt)
    · have hle_one : dhContractBC10e.c₂ / ε ≤ 1 := (div_le_one hε_pos).mpr (not_lt.mp hbc)
      have hlogB_le0 : Real.log (dhContractBC10e.c₂ / ε) ≤ 0 :=
        Real.log_nonpos (div_pos dhContractBC10e.hc₂_pos hε_pos).le hle_one
      have hdhB_le0 : dhWidth dhContractBC10e ε Q ≤ 0 :=
        (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos dhContractBC10e.hc₁_pos.le hlogB_le0) hlog4Q_pos.le)
      exact hdhB_le0.trans_lt hdhU_pos

-- ============================================================================
-- SECTION 3: FULL OPEN `#085` SOUTH-POLE BALL FOR EVERY REAL PRIMITIVE `χ`
-- ============================================================================

/-- **Theorem 4 (`GRH58c.4`): Unconditional Full Open `#085` South-Pole Ball for ALL Real Primitive `χ`:**
    Combines `GRH24` (`generalCharUnitDiskH_real_hemisphere_off_real_and_siegel_disk`) with `GRH57a`:
    1. **Effective Tatuzawa Ball (off at most one global exceptional real primitive `(q₀, χ₀)`):**
       full open `#085` South-Pole ball `min (1 / (18732 * log (4*q))) ((1 / 58000) * ε * q^(-ε) / (log (3*q))^2)`
       and full real-axis segment `[-w, 1)`.
    2. **Zero-Exception Siegel All-Conductor Ball (every `q ≥ 2`, every real primitive `χ`):**
       full open `#085` South-Pole ball `min (1 / (18732 * log (4*q))) (C * q^(-ε) / (1 + C * q^(-ε)))`
       and real-axis segment `[-(C * q^(-ε) / (1 + C * q^(-ε))), 1)` via the exact `r = 1 - 1 / β`
       conversion `1 - 1 / (1 - r) = (-r) / (1 - r)`. -/
theorem unconditional_real_char_full_south_pole_ball_tatuzawa_and_siegel :
    (∀ ε : ℝ, 0 < ε → ε < 1 / 12 →
      ∃ q₀ : ℕ, ∃ χ₀ : DirichletCharacter ℂ q₀,
        ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
          χ.IsPrimitive → χ ^ 2 = 1 → (q = q₀ → ¬ HEq χ χ₀) →
            (∀ r : ℝ,
              -((1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2) ≤ r →
              r < 1 → generalCharUnitDiskH q χ (r : ℂ) ≠ 0) ∧
            (∀ u ∈ Metric.ball (0 : ℂ)
              (min (1 / (18732 * Real.log (4 * (q : ℝ))))
                ((1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2)),
              generalCharUnitDiskH q χ u ≠ 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ C > 0, ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
        χ.IsPrimitive → χ ^ 2 = 1 →
          (∀ r : ℝ,
            -(C * (q : ℝ) ^ (-ε) / (1 + C * (q : ℝ) ^ (-ε))) ≤ r →
            r < 1 → generalCharUnitDiskH q χ (r : ℂ) ≠ 0) ∧
          (∀ u ∈ Metric.ball (0 : ℂ)
            (min (1 / (18732 * Real.log (4 * (q : ℝ))))
              (C * (q : ℝ) ^ (-ε) / (1 + C * (q : ℝ) ^ (-ε)))),
            generalCharUnitDiskH q χ u ≠ 0)) := by
  refine ⟨tatuzawa_global_hemisphere_real_axis_transfer, fun ε hε => ?_⟩
  obtain ⟨C, hC_pos, hSiegel⟩ := siegel_theorem_all_real_primitive_chars ε hε
  refine ⟨C, hC_pos, fun {q} _ hq {χ} hp h2 => ?_⟩
  have hχ_ne1 : χ ≠ 1 := ne_one_of_isPrimitive_two_le hq hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by linarith : 0 < q)
  set δ : ℝ := C * (q : ℝ) ^ (-ε)
  have hδ_pos : 0 < δ := mul_pos hC_pos (Real.rpow_pos_of_pos hq_pos _)
  set w : ℝ := δ / (1 + δ)
  have hw_lt1 : w < 1 := by dsimp only [w]; rw [div_lt_one (by linarith)]; linarith
  have hw_lt_δ : w < δ := div_lt_self hδ_pos (by linarith)
  have h_real_seg : ∀ r : ℝ, -w ≤ r → r < 1 → generalCharUnitDiskH q χ (r : ℂ) ≠ 0 := by
    intro r hr_lo hr_lt
    have hu_lt1 : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, hr_lt⟩
    have hsC : (1 : ℂ) / (1 - (r : ℂ)) = ((1 / (1 - r) : ℝ) : ℂ) := by push_cast; rfl
    by_cases hr0 : 0 ≤ r
    · have hs_ge1 : 1 ≤ (1 / (1 - (r : ℂ))).re := by
        rw [hsC, Complex.ofReal_re, le_div_iff₀ (by linarith)]; linarith
      exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hq hp hu_lt1
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) hs_ge1)
    · have hr_neg : r < 0 := not_le.mp hr0
      set β : ℝ := 1 / (1 - r)
      have h1mβ_lt : 1 - β < δ := by
        have h1eq : 1 - β = (-r) / (1 - r) := by
          dsimp only [β]; field_simp [show 1 - r ≠ 0 by linarith]; ring
        have hdiv : (-r) / (1 - r) ≤ -r := div_le_self (by linarith) (by linarith)
        linarith
      have hβ_lt : β < 1 := by dsimp only [β]; rw [div_lt_one (by linarith)]; linarith
      have hL_ne := (hSiegel hq hp h2).2 β (by linarith) hβ_lt
      rw [← hsC] at hL_ne
      exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hq hp hu_lt1 hL_ne
  refine ⟨h_real_seg, fun u hu => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hu_off : u ∈ Metric.ball (0 : ℂ) (1 / (18732 * Real.log (4 * (q : ℝ)))) :=
    Metric.mem_ball.mpr (by rw [dist_zero_right]; exact lt_of_lt_of_le hu (min_le_left _ _))
  have hu_w : ‖u‖ < w := lt_of_lt_of_le hu (min_le_right _ _)
  have hu_real : ‖u‖ < 1 / (18732 * Real.log (4 * (q : ℝ))) := lt_of_lt_of_le hu (min_le_left _ _)
  have h24 := generalCharUnitDiskH_real_hemisphere_off_real_and_siegel_disk hq hp h2 hχ_ne1
  by_cases him : u.im = 0
  · have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hu_eq, Complex.norm_real, Real.norm_eq_abs] at hu_w hu_real
    rw [hu_eq]
    by_cases hr0 : 0 ≤ u.re
    · exact h24.2.1 u.re hr0 (lt_of_le_of_lt (le_abs_self _) hu_real)
    · exact h_real_seg u.re (by linarith [(abs_lt.mp hu_w).1]) (by linarith [(abs_lt.mp hu_w).2, hw_lt1])
  · exact h24.1 u hu_off him

-- ============================================================================
-- SECTION 4: TIGHT `1/3698` / `1/5200` `GRH38` CRESCENT & `GRH28` FILTER UPGRADE
-- ============================================================================

private theorem grh38_tight_3698_crescent_single {ρ : ℂ} {T : ℝ}
    (hmem : ρ ∈ riemannZetaZeros) (hSH : InSouthernHemisphere ρ) (hT : |ρ.im| ≤ T) :
    ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3)) ∧
    ρ.re < 1 - 1 / (3698 * Real.log (T + 3)) ∧
    (1 / 5200 : ℝ) ≤ ‖mobiusUnitDiskU ρ‖ ∧ ‖mobiusUnitDiskU ρ‖ ≤ 1 ∧
    (1 / 2 < ρ.re → ‖mobiusUnitDiskU ρ‖ < 1) ∧
    (∀ {a : ℝ}, 1 < a →
      a ^ (ρ.re - 1) < a ^ (-(1 / (3698 * Real.log (T + 3)))) ∧
      a ^ (-(1 / (3698 * Real.log (T + 3)))) < 1) := by
  have hz0 : riemannZeta ρ = 0 := mem_riemannZetaZeros.mp hmem
  have hlt_ρ : ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3)) := by
    by_contra hge
    exact riemannZeta_deLaValleePoussin_zero_free_tight_3698 (not_lt.mp hge) hz0
  have hlog_ρ : 0 < Real.log (|ρ.im| + 3) := Real.log_pos (by linarith [abs_nonneg ρ.im])
  have hlog_le : Real.log (|ρ.im| + 3) ≤ Real.log (T + 3) :=
    Real.log_le_log (by linarith [abs_nonneg ρ.im]) (by linarith)
  have hlog_T : 0 < Real.log (T + 3) := hlog_ρ.trans_le hlog_le
  have hdiv_le : 1 / (3698 * Real.log (T + 3)) ≤ 1 / (3698 * Real.log (|ρ.im| + 3)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hlt_T : ρ.re < 1 - 1 / (3698 * Real.log (T + 3)) := lt_of_lt_of_le hlt_ρ (by linarith)
  obtain ⟨hne0, hns_le1, _⟩ := (southernHemisphere_iff_mobius_and_spectralAbsorber ρ).1 hSH
  have hu_le1 : ‖mobiusUnitDiskU ρ‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq] at hns_le1
    nlinarith [norm_nonneg (mobiusUnitDiskU ρ)]
  have hu_off : 1 / 2 < ρ.re → ‖mobiusUnitDiskU ρ‖ < 1 := fun hgt => by
    have hns := (mobiusUnitInversion_criticalLine_iff_unitCircle hne0).2.2.2.mp hgt
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg (mobiusUnitDiskU ρ)]
  have hge_ball : (1 / 5200 : ℝ) ≤ ‖mobiusUnitDiskU ρ‖ := by
    rcases eq_or_lt_of_le hSH.1 with heq | hgt
    · have hns := (mobiusUnitInversion_criticalLine_iff_unitCircle hne0).2.2.1.mpr heq.symm
      rw [Complex.normSq_eq_norm_sq] at hns
      have : ‖mobiusUnitDiskU ρ‖ = 1 := by nlinarith [norm_nonneg (mobiusUnitDiskU ρ)]
      linarith
    · by_contra hlt_5200
      have hu_norm := not_le.mp hlt_5200
      have hu_lt1 : ‖mobiusUnitDiskU ρ‖ < 1 := hu_norm.trans (by norm_num)
      have hs_eq : (1 : ℂ) / (1 - mobiusUnitDiskU ρ) = ρ := by
        unfold mobiusUnitDiskU; field_simp [hne0]; ring
      obtain ⟨_, hre_strict, _, him_small⟩ := mobius_south_pole_re_im_bounds hu_lt1
      rw [hs_eq] at hre_strict him_small
      have hu_ne0 : mobiusUnitDiskU ρ ≠ 0 := fun h => by
        have hρ1 : ρ = 1 := by rw [← hs_eq, h]; norm_num
        linarith [hSH.2, show ρ.re = 1 by rw [hρ1]; simp]
      have him_lt : |ρ.im| < 1 / 1000 := him_small (by linarith)
      have hlog_lt : Real.log (|ρ.im| + 3) < 11 / 10 := by
        have hlt : |ρ.im| + 3 < 3001 / 1000 := by linarith
        exact (Real.log_lt_log (by positivity) hlt).trans log_three_point_zero_zero_one_lt
      have hden_lt : 3698 * Real.log (|ρ.im| + 3) < 5200 := by linarith only [hlog_lt]
      have h1m_lt : 1 - ρ.re < 1 / (3698 * Real.log (|ρ.im| + 3)) :=
        (hre_strict hu_ne0).trans (hu_norm.trans (div_lt_div_of_pos_left one_pos (by positivity) hden_lt))
      exact riemannZeta_deLaValleePoussin_zero_free_tight_3698 (by linarith) hz0
  exact ⟨hlt_ρ, hlt_T, hge_ball, hu_le1, hu_off, fun {a} ha =>
    ⟨Real.rpow_lt_rpow_of_exponent_lt ha (by linarith),
     Real.rpow_lt_one_of_one_lt_of_neg ha (by rw [neg_lt_zero]; positivity)⟩⟩

/-- **Theorem 5 (`GRH58c.5`): `GRH38` Tight `1/3698` Crescent, `1/5200` Ball & `GRH28` Filter Upgrade:**
    Upgrades `GRH28`'s `1/8000` / `1/9000` crescent and damping bounds to `GRH38`'s tightened `1/3698`
    strip and `1/5200` South-Pole ball (`riemannZeta_deLaValleePoussin_zero_free_tight_3698`,
    `xiUnitDiskH_hemisphere_crescent_zero_free_tight_3698`), preserving exact `fejerZeroShellSum` and
    `finiteZeroShellSum` filter invariance and quadratic Fejer shell damping on `(S², (S+1)²)`. -/
theorem grh38_tight_3698_crescent_zero_exclusion_and_damping :
    (∀ {ρ : ℂ} {T : ℝ}, ρ ∈ riemannZetaZeros → InSouthernHemisphere ρ → |ρ.im| ≤ T →
      ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3)) ∧
      ρ.re < 1 - 1 / (3698 * Real.log (T + 3)) ∧
      (1 / 5200 : ℝ) ≤ ‖mobiusUnitDiskU ρ‖ ∧ ‖mobiusUnitDiskU ρ‖ ≤ 1 ∧
      (1 / 2 < ρ.re → ‖mobiusUnitDiskU ρ‖ < 1) ∧
      (∀ {a : ℝ}, 1 < a →
        a ^ (ρ.re - 1) < a ^ (-(1 / (3698 * Real.log (T + 3)))) ∧
        a ^ (-(1 / (3698 * Real.log (T + 3)))) < 1)) ∧
    ((∀ u : ℂ, ‖u‖ < 1 →
        Complex.normSq (u - 1 / 2) - 1 / 4 ≤
          Complex.normSq (1 - u) / (3698 * Real.log (|(1 / (1 - u)).im| + 3)) →
        xiUnitDiskH u ≠ 0) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) (1 / 5200), xiUnitDiskH u ≠ 0)) ∧
    (∀ (Z : Finset ℂ) (a b : ℝ), (∀ ρ ∈ Z, ρ ∈ riemannZetaZeros ∧ InSouthernHemisphere ρ) →
      Z.filter (fun ρ => ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3))) = Z ∧
      fejerZeroShellSum (Z.filter (fun ρ => ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3)))) a b =
        fejerZeroShellSum Z a b) ∧
    (∀ (Z : Finset ℂ) (S : ℕ), 1 ≤ S →
      (∀ ρ ∈ Z, ρ ∈ riemannZetaZeros ∧ InSouthernHemisphere ρ) →
      let a : ℝ := ((S * S : ℕ) : ℝ)
      let b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
      let hi : ℝ := (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)
      let Z_filt := Z.filter (fun ρ => ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3)))
      Z_filt = Z ∧ fejerZeroShellSum Z_filt a b = fejerZeroShellSum Z a b ∧
      finiteZeroShellSum Z_filt a hi = finiteZeroShellSum Z a hi ∧
      (∀ {T : ℝ}, (∀ ρ ∈ Z, |ρ.im| ≤ T) →
        ‖fejerZeroShellSum Z_filt a b‖ ≤ ∑ ρ ∈ Z,
          9 * ((S : ℝ) + 1 / 2) * a ^ (-(1 / (3698 * Real.log (T + 3)))) /
            (1 + |ρ.im| * (((S : ℝ) + 1 / 2) / b)) ^ 2)) := by
  have hfilt_fn : ∀ (Z : Finset ℂ) (a b : ℝ),
      (∀ ρ ∈ Z, ρ ∈ riemannZetaZeros ∧ InSouthernHemisphere ρ) →
      Z.filter (fun ρ => ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3))) = Z ∧
      fejerZeroShellSum (Z.filter (fun ρ => ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3)))) a b =
        fejerZeroShellSum Z a b := by
    intro Z a b hZ
    have hfilt : Z.filter (fun ρ => ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3))) = Z :=
      Finset.filter_true_of_mem fun ρ hρ =>
        (grh38_tight_3698_crescent_single (hZ ρ hρ).1 (hZ ρ hρ).2 le_rfl).1
    exact ⟨hfilt, by rw [hfilt]⟩
  refine ⟨fun h1 h2 h3 => grh38_tight_3698_crescent_single h1 h2 h3,
    ⟨xiUnitDiskH_hemisphere_crescent_zero_free_tight_3698.1,
     xiUnitDiskH_hemisphere_crescent_zero_free_tight_3698.2.1⟩,
    hfilt_fn, fun Z S hS hZ => ?_⟩
  dsimp only
  set a : ℝ := ((S * S : ℕ) : ℝ)
  set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
  set hi : ℝ := (((S + 1) * (S + 1) - 1 : ℕ) : ℝ)
  set Z_filt := Z.filter (fun ρ => ρ.re < 1 - 1 / (3698 * Real.log (|ρ.im| + 3)))
  obtain ⟨hfilt, hfej⟩ := hfilt_fn Z a b hZ
  have hfin : finiteZeroShellSum Z_filt a hi = finiteZeroShellSum Z a hi := by
    dsimp only [Z_filt]; rw [hfilt]
  refine ⟨hfilt, hfej, hfin, fun {T} hT => ?_⟩
  rw [hfej]; unfold fejerZeroShellSum
  refine (norm_sum_le Z _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  have ha1 : 1 ≤ a := by dsimp only [a]; exact_mod_cast (by nlinarith : 1 ≤ S * S)
  have hab : a < b := by dsimp only [a, b]; exact_mod_cast (by nlinarith : S * S < (S + 1) * (S + 1))
  have hD_eq : (b - a) / 2 = (S : ℝ) + 1 / 2 := by dsimp only [a, b]; push_cast; ring
  have hρ_cr := grh38_tight_3698_crescent_single (hZ ρ hρ).1 (hZ ρ hρ).2 (hT ρ hρ)
  have hquad := (fejerMellinTransform_exact_and_quadratic_decay (by linarith) hab
    (by linarith [(hZ ρ hρ).2.1]) (hZ ρ hρ).2.2.le).2.2.2
  rw [hD_eq] at hquad
  have hpow_le : a ^ (ρ.re - 1) ≤ a ^ (-(1 / (3698 * Real.log (T + 3)))) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by linarith [hρ_cr.2.1])
  exact hquad.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity))

end

#print axioms unconditional_deuringHeilbronn_twin_gate4_siegel_character_dichotomy
#print axioms unconditional_allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge
#print axioms dhContractUnconditional_explicit_crossover_receipts
#print axioms unconditional_real_char_full_south_pole_ball_tatuzawa_and_siegel
#print axioms grh38_tight_3698_crescent_zero_exclusion_and_damping

end ExactFlickerTheorem.RiemannHypothesis.Research.Q1UnconditionalDownstreamWiringBridge
