module

public import RiemannHypothesis.Research.DistinctCharDeuringHeilbronnTightEngine
public import RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
public import RiemannHypothesis.Research.DeuringHeilbronnToTwinGate4Bridge
public import TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
public import TwinPrimes.Research.Gate4CharacterFTDMOriginWeld

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4Mod210TightBridge

open Complex Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnCoreEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronDeuringHeilbronnShiftsEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnToTwinGate4Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DistinctCharDeuringHeilbronnTightEngine
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
open ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld

@[expose] public section

/-!
# `GRH61a` (`1/42`, `dhContractDistinct`) × Twin Gate 4 × Mod-`210` (`15`-Class) Tight Bridge

1. Upgrade ratios (`55/6 > 9`, `520/129`, `2.5e13`), `ε`-crossover bounds (`< 4.74e-17` vs `> 1.23e-3`),
   and `DeuringHeilbronnToTwinGate4Bridge` upgrade from `dhContractUnconditional` to `dhContractDistinct` (`1/42`).
2. `mod210TwinAdmissible` (`card = 15`, `simp`/`norm_num`), 15-class `InertSmall` partition & pigeonhole,
   and `TwinGate4HeathBrownInterface` discharging `G4-A` + `G4-B` + non-Siegel branch into `TwinAt` & `IsTwinPrimeSlot`.
3. Formal `R5-GUARD-T3` adversarial witness: total splitting above `√(hi + 2)` forces `TwinWinners = 0`, `ratio = 1`.
-/

-- SECTION 1: `GRH61a` (`1/42`, `dhContractDistinct`) UPGRADE & CROSSOVER BOUNDS

/-- Exact quantitative `GRH61a` (`1/42`, `dhContractDistinct`) upgrade ratios and `ε`-crossover bounds. -/
theorem grh61a_dh_upgrade_ratios :
    ((1 / 42 : ℝ) / (1 / 385 : ℝ) = 55 / 6 ∧ (9 : ℝ) < (1 / 42 : ℝ) / (1 / 385 : ℝ)) ∧
    (dhContractDistinct.c₁ / dhContractUnconditional.c₁ = 520 / 129) ∧
    (dhContractDistinct.c₂ / dhContractUnconditional.c₂ = 25000000000000) ∧
    (dhContractUnconditional.δ_abs < dhContractDistinct.δ_abs ∧
      dhContractDistinct.δ_abs = 1 / 43 ∧ dhContractUnconditional.δ_abs = 1 / 45) ∧
    ((dhContractDistinct.c₂ / Real.exp 1) / (dhContractUnconditional.c₂ / Real.exp 1) = 25000000000000 ∧
      dhContractUnconditional.c₂ / Real.exp 1 < 474 / 10 ^ 19 ∧
      459 / 10 ^ 6 < dhContractDistinct.c₂ / Real.exp 1) ∧
    (dhContractUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractUnconditional.c₁) < 474 / 10 ^ 19 ∧
      123 / 10 ^ 5 < dhContractDistinct.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinct.c₁) ∧
      (25 * 10 ^ 12 : ℝ) <
        (dhContractDistinct.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinct.c₁)) /
          (dhContractUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractUnconditional.c₁))) := by
  have hexp_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_lt : Real.exp 1 < (2719 / 1000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h_cross_uncond : dhContractUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractUnconditional.c₁) < 474 / 10 ^ 19 := by
    unfold dhContractUnconditional; dsimp only
    rw [show -(1 / 18732 : ℝ) / (1 / 1040 : ℝ) = -(260 / 4683 : ℝ) by norm_num, Real.exp_neg]
    have h1 : (250 / 237 : ℝ) < Real.exp (260 / 4683 : ℝ) := by
      calc (250 / 237 : ℝ) < (260 / 4683 : ℝ) + 1 := by norm_num
        _ ≤ Real.exp (260 / 4683 : ℝ) := Real.add_one_le_exp _
    have h2 : (Real.exp (260 / 4683 : ℝ))⁻¹ < 237 / 250 := by rw [inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]; nlinarith [h1]
    calc (1 / (2 * 10 ^ 16) : ℝ) * (Real.exp (260 / 4683 : ℝ))⁻¹ < (1 / (2 * 10 ^ 16) : ℝ) * (237 / 250) := by gcongr
      _ = 474 / 10 ^ 19 := by norm_num
  have h_cross_dist : 123 / 10 ^ 5 < dhContractDistinct.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinct.c₁) := by
    unfold dhContractDistinct; dsimp only; rw [show -(1 / 18732 : ℝ) / (1 / 258 : ℝ) = -(43 / 3122 : ℝ) by norm_num]
    have h1 : (123 / 125 : ℝ) < Real.exp (-(43 / 3122 : ℝ)) := by
      calc (123 / 125 : ℝ) < -(43 / 3122 : ℝ) + 1 := by norm_num
        _ ≤ Real.exp (-(43 / 3122 : ℝ)) := Real.add_one_le_exp _
    calc (123 / 10 ^ 5 : ℝ) = (1 / 800 : ℝ) * (123 / 125) := by norm_num
      _ < (1 / 800 : ℝ) * Real.exp (-(43 / 3122 : ℝ)) := by gcongr
  refine ⟨⟨by norm_num, by norm_num⟩, by unfold dhContractDistinct dhContractUnconditional; norm_num,
    by unfold dhContractDistinct dhContractUnconditional; norm_num,
    ⟨by unfold dhContractDistinct dhContractUnconditional; norm_num, rfl, rfl⟩,
    ⟨by unfold dhContractDistinct dhContractUnconditional; dsimp only; field_simp [(Real.exp_pos 1).ne']; norm_num,
     by unfold dhContractUnconditional; dsimp only; rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith [hexp_gt],
     by unfold dhContractDistinct; dsimp only; rw [lt_div_iff₀ (Real.exp_pos 1)]; nlinarith [hexp_lt]⟩,
    ⟨h_cross_uncond, h_cross_dist, ?_⟩⟩
  rw [lt_div_iff₀ (by unfold dhContractUnconditional; positivity)]
  calc (25 * 10 ^ 12 : ℝ) * (dhContractUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractUnconditional.c₁))
      < (25 * 10 ^ 12 : ℝ) * (474 / 10 ^ 19) := by gcongr
    _ < 123 / 10 ^ 5 := by norm_num
    _ < dhContractDistinct.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinct.c₁) := h_cross_dist

/-- Public `GRH61a` `1/42` distinct-character Deuring–Heilbronn bound via `unconditional_dh_distinct_tight_core`. -/
theorem grh61a_distinct_chars_tight_42 {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1) (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1) (hρ₂_zero : DirichletCharacter.LFunction χ₂ ρ₂ = 0) :
    let L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|ρ₂.im| + 3))
    min (1 / 42 : ℝ) ((1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L))) ≤ 1 - ρ₂.re := by
  intro L
  have hN1_3 : 3 ≤ N₁ := three_le_of_primitive_two_le hN₁ h₁p
  have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hL_gt : 2 < L := by
    rw [show L = Real.log ((N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3))) by dsimp only [L]; congr 1; ring]
    exact log_two_le_gt_two hN1_3 (by nlinarith [abs_nonneg ρ₂.im])
  have hN1_exp : (N₁ : ℝ) ≤ Real.exp L := by
    rw [Real.exp_log (by positivity)]
    have : (1 : ℝ) ≤ (N₂ : ℝ) * (|ρ₂.im| + 3) := by nlinarith [abs_nonneg ρ₂.im]
    calc (N₁ : ℝ) = (N₁ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3)) := by gcongr
      _ = (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) := by ring
  refine unconditional_dh_distinct_tight_core (χ₂ := χ₂) hN1_3
    (fun h1 => by have hp := h₁p; rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hp; linarith)
    h₁2 hβ₁_lt hβ₁_zero hρ₂_re hL_gt hN1_exp ?_
  intro Z_nat X _ hX hρ₂_lo
  have hsh := shift3_distinct_char_bound (Z := Z_nat) hN₁ hN₂ h₁p h₂p h₁2 hdist hρ₂_lo hρ₂_re hρ₂_zero hX
  have hexp2L : (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 3) ^ 2 = Real.exp (2 * L) := by
    rw [show Real.exp (2 * L) = (Real.exp L) ^ 2 by rw [← Real.exp_natCast_mul]; simp, Real.exp_log (by positivity)]; ring
  rw [← hexp2L]; exact hsh.trans_eq (by ring)

/-- Upgraded `DeuringHeilbronnToTwinGate4Bridge` strip & Twin Gate 4 dichotomy under `dhContractDistinct` (`GRH61a`). -/
theorem grh61a_deuringHeilbronn_twin_gate4_dichotomy_upgrade
    {Q N₁ : ℕ} [NeZero N₁] (hQ : 2 ≤ Q) (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q)
    {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₁_page : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁)
    {D step b₁ b₂ L m : ℕ} {χT : ℕ → ℤ} (Q_sel Q₂ : Finset ℕ)
    (hχT : IsPrimeQuadChar D χT) (hD7 : 7 ≤ D) (hD34 : χT (D - 1) = -1)
    (hb : b₁ ≤ b₂) (hcop_sD : Nat.Coprime step D) (hgap_D : ¬ (D ∣ (b₂ - b₁)))
    (hdisj : Disjoint Q_sel Q₂) (hD_sel : D ∉ Q_sel) (hD_Q₂ : D ∉ Q₂)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQ₂ : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) ∧
      ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) q d = 4) :
    let ε := (1 - β₁) * Real.log (4 * (Q : ℝ)); let r_Page := 1 / (18732 * Real.log (4 * (Q : ℝ)))
    let r_DH := max r_Page (dhWidth dhContractDistinct ε Q)
    let P₁ := D * ∏ q ∈ Q_sel, q; let P₂ := ∏ q ∈ Q₂, q; let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let S_live := charFTDMLiveChannels D χT Q_sel step b₁ b₂
    let f₁ : ℕ → ℕ := fun r => (if χT (step * r + b₁) = -1 ∧ χT (step * r + b₂) = -1 then 1 else 0) * harmonicBothOpenInd Q_sel step b₁ b₂ r
    let S_zero := (Finset.range (P₁ * P₂)).filter (fun a => slidingWindowCount (P₁ * P₂) L (fun j => f₁ j * harmonicBothOpenInd Q₂ step b₁ b₂ j) a = 0)
    DeuringHeilbronnStripHypothesis dhContractDistinct Q χ₁ β₁ ∧
    (((∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
        ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
      (ε < dhContractDistinct.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinct.c₁) → r_Page < dhContractDistinct.δ_abs → r_Page < r_DH)) ∧
      (4 * (S_live.card : ℤ) = ((D : ℤ) - 3) * ((∏ q ∈ Q_sel, (q - 2) : ℕ) : ℤ) ∧
        (L = m * P₁ → P₂ ^ (m * S_live.card) * S_zero.card ≤ P₁ * P₂ * (P₂ - Tw₂) ^ (m * S_live.card)))) ∧
    (0 < ε → ε < dhContractDistinct.c₂ → dhWidth dhContractUnconditional ε Q ≤ dhWidth dhContractDistinct ε Q) := by
  have hdh := dhContractDistinct_strip_hypothesis_distinct_chars hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero
  exact ⟨hdh, deuringHeilbronn_twin_gate4_siegel_character_dichotomy dhContractDistinct hQ hN₁ hN₁Q h₁p h₁2
    hβ₁_lt hβ₁_zero hβ₁_page hdh Q_sel Q₂ hχT hD7 hD34 hb hcop_sD hgap_D hdisj hD_sel hD_Q₂ hQsel hQ₂,
    fun hε_pos hε_lt => dhContractDistinct_beats_unconditional.2.2.2.2 Q hQ _ hε_pos hε_lt⟩

-- SECTION 2: MOD-`210` (`15` CLASSES), `InertSmall` PARTITION & HEATH-BROWN INTERFACE

/-- Exact `15` twin-admissible residue classes modulo `P₄# = 210` (`r` and `r + 2` both coprime to `210`). -/
def mod210TwinAdmissible : Finset ℕ := {11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 167, 179, 191, 197, 209}

/-- Exact cardinality `mod210TwinAdmissible.card = 15` via `simp` / `norm_num`. -/
theorem mod210TwinAdmissible_card_eq_15 : mod210TwinAdmissible.card = 15 := by
  unfold mod210TwinAdmissible
  repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)]
  rw [Finset.card_singleton]

private lemma coprime210_iff (r : ℕ) : Nat.Coprime r 210 ↔ r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0 := by
  rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num,
    Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  have hf : ∀ p : ℕ, Nat.Prime p → (Nat.Coprime r p ↔ r % p ≠ 0) := fun p hp => by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [hf 2 (by norm_num), hf 3 (by norm_num), hf 5 (by norm_num), hf 7 (by norm_num)]

/-- Complete CRT characterization of `mod210TwinAdmissible`. -/
theorem mem_mod210TwinAdmissible_iff (r : ℕ) :
    r ∈ mod210TwinAdmissible ↔ (r < 210 ∧ Nat.Coprime r 210 ∧ Nat.Coprime (r + 2) 210) := by
  constructor
  · intro hr; unfold mod210TwinAdmissible at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rintro ⟨hr_lt, hc1, hc2⟩
    obtain ⟨h2_1, h3_1, h5_1, h7_1⟩ := (coprime210_iff r).mp hc1
    obtain ⟨_, h3_2, h5_2, h7_2⟩ := (coprime210_iff (r + 2)).mp hc2
    have hr6_eq : r % 6 = 5 := by
      have hm2 := Nat.mod_mod_of_dvd r (by norm_num : 2 ∣ 6); have hm3 := Nat.mod_mod_of_dvd r (by norm_num : 3 ∣ 6)
      have hm3_2 : ((r % 6) + 2) % 3 = (r + 2) % 3 := by rw [Nat.add_mod, hm3, ← Nat.add_mod]
      match h6 : r % 6 with
      | 0 => exfalso; apply h2_1; rw [← hm2, h6]
      | 2 => exfalso; apply h2_1; rw [← hm2, h6]
      | 4 => exfalso; apply h2_1; rw [← hm2, h6]
      | 1 => exfalso; apply h3_2; rw [← hm3_2, h6]
      | 3 => exfalso; apply h3_1; rw [← hm3, h6]
      | 5 => rfl
      | _ + 6 => exfalso; linarith [Nat.mod_lt r (by norm_num : 0 < 6)]
    have hr30 : r % 30 = 11 ∨ r % 30 = 17 ∨ r % 30 = 29 := by
      have h30_6 : (r % 30) % 6 = 5 := by rw [Nat.mod_mod_of_dvd r (by norm_num : 6 ∣ 30), hr6_eq]
      have hm5 := Nat.mod_mod_of_dvd r (by norm_num : 5 ∣ 30)
      have hm5_2 : ((r % 30) + 2) % 5 = (r + 2) % 5 := by rw [Nat.add_mod, hm5, ← Nat.add_mod]
      have heq30 : r % 30 = 6 * ((r % 30) / 6) + 5 := by rw [← h30_6, Nat.div_add_mod]
      have hq5_lt : (r % 30) / 6 < 5 := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by linarith [Nat.mod_lt r (by norm_num : 0 < 30)])
      match hq : (r % 30) / 6 with
      | 0 => rw [hq] at heq30; exfalso; apply h5_1; rw [← hm5, heq30]
      | 1 => rw [hq] at heq30; exact Or.inl heq30
      | 2 => rw [hq] at heq30; exact Or.inr (Or.inl heq30)
      | 3 => rw [hq] at heq30; exfalso; apply h5_2; rw [← hm5_2, heq30]
      | 4 => rw [hq] at heq30; exact Or.inr (Or.inr heq30)
      | _ + 5 => exfalso; linarith
    have heq210 : r = 30 * (r / 30) + r % 30 := (Nat.div_add_mod r 30).symm
    have hq7_lt : r / 30 < 7 := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by linarith)
    have hq7 : r / 30 = 0 ∨ r / 30 = 1 ∨ r / 30 = 2 ∨ r / 30 = 3 ∨ r / 30 = 4 ∨ r / 30 = 5 ∨ r / 30 = 6 := by
      match h : r / 30 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp | _ + 7 => exfalso; linarith
    rcases hq7 with hq0 | hq0 | hq0 | hq0 | hq0 | hq0 | hq0 <;> rcases hr30 with hr30 | hr30 | hr30 <;>
      (rw [hq0, hr30] at heq210; norm_num at heq210; subst heq210;
        first | (exfalso; apply h7_1; norm_num; done) | (exfalso; apply h7_2; norm_num; done) |
          (simp only [mod210TwinAdmissible, Finset.mem_insert, Finset.mem_singleton]; norm_num))

private lemma coprime_210_of_rough_mod {q n x : ℕ} (hq11 : 11 ≤ q) (hx : x = n % 210 ∨ x = n % 210 + 2)
    (hrough : ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) : Nat.Coprime x 210 := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
  set p := (x.gcd 210).minFac
  have hp_pr : Nat.Prime p := Nat.minFac_prime hne1
  have hp_dvd_210 : p ∣ 210 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have hp_lt_11 : p < 11 := by
    rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num] at hp_dvd_210
    rcases hp_pr.dvd_mul.mp hp_dvd_210 with h2 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hp_pr (by norm_num : Nat.Prime 2)).mp h2]; norm_num
    · rcases hp_pr.dvd_mul.mp h1 with h3 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hp_pr (by norm_num : Nat.Prime 3)).mp h3]; norm_num
      · rcases hp_pr.dvd_mul.mp h2 with h5 | h7
        · rw [(Nat.prime_dvd_prime_iff_eq hp_pr (by norm_num : Nat.Prime 5)).mp h5]; norm_num
        · rw [(Nat.prime_dvd_prime_iff_eq hp_pr (by norm_num : Nat.Prime 7)).mp h7]; norm_num
  have hp_dvd_x : p ∣ x := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have hmod_add : 210 * (n / 210) + n % 210 = n := Nat.div_add_mod n 210
  have hp_dvd_mul : p ∣ 210 * (n / 210) := dvd_mul_of_dvd_left hp_dvd_210 (n / 210)
  rcases hx with rfl | rfl
  · exact (hrough p (lt_of_lt_of_le hp_lt_11 hq11) hp_pr).1 (by rw [← hmod_add]; exact dvd_add hp_dvd_mul hp_dvd_x)
  · exact (hrough p (lt_of_lt_of_le hp_lt_11 hq11) hp_pr).2
      (by rw [← show 210 * (n / 210) + (n % 210 + 2) = n + 2 by rw [← add_assoc, hmod_add]]; exact dvd_add hp_dvd_mul hp_dvd_x)

/-- Every `q`-rough pair `(n, n + 2)` with `11 ≤ q` satisfies `n % 210 ∈ mod210TwinAdmissible`. -/
theorem mem_mod210TwinAdmissible_of_rough11 {q n : ℕ} (hq11 : 11 ≤ q)
    (hrough : ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) : n % 210 ∈ mod210TwinAdmissible :=
  (mem_mod210TwinAdmissible_iff (n % 210)).mpr
    ⟨Nat.mod_lt n (by norm_num), coprime_210_of_rough_mod hq11 (Or.inl rfl) hrough,
      coprime_210_of_rough_mod hq11 (Or.inr rfl) hrough⟩

private lemma fiberwise_minFac_sum (S_mm P_inert_sq : Finset ℕ)
    (hmem_adm : ∀ n ∈ S_mm, n % 210 ∈ mod210TwinAdmissible) (P : ℕ → Prop) (f : ℕ → ℕ) :
    (∑ r ∈ P_inert_sq, ((S_mm.filter P).filter (fun n => f n = r)).card) =
      ∑ c ∈ mod210TwinAdmissible, ∑ r ∈ P_inert_sq,
        (((S_mm.filter (fun n => n % 210 = c)).filter P).filter (fun n => f n = r)).card := by
  rw [Finset.sum_congr rfl (fun r _ => Finset.card_eq_sum_card_fiberwise
    (fun n hn => hmem_adm n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  congr 1; ext n; simp only [Finset.mem_filter]; tauto

/-- 15-class Mod-`210` partition of `S_mm`, `S_bothComp`, `InertSmall_lo`, `InertSmall_hi`,
    per-class `R13.6` survival, and discrete pigeonhole `∃ c ∈ mod210TwinAdmissible, S_mm.card ≤ 15 * (S_cls c).card`. -/
theorem gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi : ℕ} (hχ : IsDiscreteQuadChar χ) (hq11 : 11 ≤ q) (hhi : hi + 2 < q ^ 3)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) :
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
    let S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))
    let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
    let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
    let S_cls : ℕ → Finset ℕ := fun c => S_mm.filter (fun n => n % 210 = c)
    let S_cls_both : ℕ → Finset ℕ := fun c => (S_cls c).filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))
    let InertSmall_cls_lo : ℕ → ℕ := fun c =>
      ∑ r ∈ P_inert_sq, (((S_cls c).filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
    let InertSmall_cls_hi : ℕ → ℕ := fun c =>
      ∑ r ∈ P_inert_sq, (((S_cls c).filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
    mod210TwinAdmissible.card = 15 ∧ (∀ n ∈ S_mm, n % 210 ∈ mod210TwinAdmissible) ∧
    (S_mm.card = ∑ c ∈ mod210TwinAdmissible, (S_cls c).card) ∧ (S_bothComp.card = ∑ c ∈ mod210TwinAdmissible, (S_cls_both c).card) ∧
    (InertSmall_lo = ∑ c ∈ mod210TwinAdmissible, InertSmall_cls_lo c) ∧ (InertSmall_hi = ∑ c ∈ mod210TwinAdmissible, InertSmall_cls_hi c) ∧
    ((∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + 2) → Nat.Prime p → χ p ≠ 1) →
      ∀ c ∈ mod210TwinAdmissible, InertSmall_cls_lo c + InertSmall_cls_hi c < (S_cls c).card + (S_cls_both c).card →
        ∃ n ∈ S_cls c, Nat.Prime n ∧ Nat.Prime (n + 2)) ∧
    (∃ c ∈ mod210TwinAdmissible, S_mm.card ≤ 15 * (S_cls c).card) := by
  intro P_inert_sq S_bothComp InertSmall_lo InertSmall_hi S_cls S_cls_both InertSmall_cls_lo InertSmall_cls_hi
  have hmem_adm : ∀ n ∈ S_mm, n % 210 ∈ mod210TwinAdmissible := fun n hn => mem_mod210TwinAdmissible_of_rough11 hq11 (hS n hn).2.2.2.2
  have hcard_Smm : S_mm.card = ∑ c ∈ mod210TwinAdmissible, (S_cls c).card := Finset.card_eq_sum_card_fiberwise hmem_adm
  have hcard_both : S_bothComp.card = ∑ c ∈ mod210TwinAdmissible, (S_cls_both c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n => n % 210) (fun n hn => hmem_adm n (Finset.mem_filter.mp hn).1)]
    refine Finset.sum_congr rfl fun c _ => ?_; congr 1; ext n; simp only [S_cls_both, S_cls, Finset.mem_filter]; tauto
  have hper_cls : (∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + 2) → Nat.Prime p → χ p ≠ 1) →
      ∀ c ∈ mod210TwinAdmissible, InertSmall_cls_lo c + InertSmall_cls_hi c < (S_cls c).card + (S_cls_both c).card →
        ∃ n ∈ S_cls c, Nat.Prime n ∧ Nat.Prime (n + 2) := fun hnosplit c _ hlt =>
    ((gate3b_gate4_korial3_origin_pinned_twin_survival_bridge (S_cls c) (gap := 2) hχ (by linarith) hhi le_rfl
      (fun n hn => hS n (Finset.mem_filter.mp hn).1)).2 hnosplit).2.2 hlt
  have hpig : ∃ c ∈ mod210TwinAdmissible, S_mm.card ≤ 15 * (S_cls c).card := by
    by_contra hno
    have hall : ∀ c ∈ mod210TwinAdmissible, 15 * (S_cls c).card < S_mm.card := fun c hc => by
      by_contra hle; exact hno ⟨c, hc, Nat.le_of_not_lt hle⟩
    have hsum_lt := Finset.sum_lt_sum (fun c hc => le_of_lt (hall c hc))
      ⟨11, by simp [mod210TwinAdmissible], hall 11 (by simp [mod210TwinAdmissible])⟩
    rw [← Finset.mul_sum, ← hcard_Smm, Finset.sum_const, mod210TwinAdmissible_card_eq_15, smul_eq_mul] at hsum_lt; linarith
  exact ⟨mod210TwinAdmissible_card_eq_15, hmem_adm, hcard_Smm, hcard_both,
    by dsimp only [InertSmall_lo, InertSmall_cls_lo, S_cls]; convert fiberwise_minFac_sum S_mm P_inert_sq hmem_adm (fun n => ¬ Nat.Prime n) Nat.minFac,
    by dsimp only [InertSmall_hi, InertSmall_cls_hi, S_cls]; convert fiberwise_minFac_sum S_mm P_inert_sq hmem_adm (fun n => ¬ Nat.Prime (n + 2)) (fun n => (n + 2).minFac),
    hper_cls, hpig⟩

/-- **Heath-Brown Siegel-Zero Discharge Interface (`G4-A` + `G4-B` + `GRH61a` + `R10.6`):**
    Bundles `DeuringHeilbronnStripHypothesis dhContractDistinct Q χ₁ β₁` with `G4-A` (`SplitSmall = 0` &
    `0 < L_mm`), `G4-B` (`InertSmall_lo + InertSmall_hi < S_mm.card + S_bothComp.card` across `mod210TwinAdmissible`),
    and the `¬ P_Siegel` Gate 2 `T5` branch of `R10.6`. -/
structure TwinGate4HeathBrownInterface (P_Siegel : Prop) : Prop where
  siegel_g4_branch : P_Siegel → ∀ H : ℕ,
    ∃ (Q N₁ : ℕ) (_ : NeZero N₁), 2 ≤ Q ∧ 2 ≤ N₁ ∧ N₁ ≤ Q ∧ ∃ (χ₁ : DirichletCharacter ℂ N₁) (β₁ : ℝ),
      χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ β₁ < 1 ∧ DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 ∧
      DeuringHeilbronnStripHypothesis dhContractDistinct Q χ₁ β₁ ∧
      ∃ (S_mm : Finset ℕ) (χ : ℕ → ℤ) (q hi L_mm : ℕ),
        IsDiscreteQuadChar χ ∧ 11 ≤ q ∧ hi + 2 < q ^ 3 ∧ L_mm ≤ S_mm.card ∧ 0 < L_mm ∧
        (∀ n ∈ S_mm, H < n ∧ q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
          ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) ∧
        (∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + 2) → Nat.Prime p → χ p ≠ 1) ∧
        (let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
         let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
         let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
         InertSmall_lo + InertSmall_hi < L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card)
  no_siegel_branch : ¬ P_Siegel → ∀ H : ℕ, ∃ (W lo hi q : ℕ) (L : List ℕ),
    H < lo ∧ 2 ≤ lo ∧ Nat.Prime q ∧ 5 ≤ q ∧ hi + 2 < q ^ 3 ∧ (∀ ℓ ∈ L, Nat.Prime ℓ ∧ 5 ≤ ℓ ∧ ℓ < q) ∧
    (∀ p : ℕ, Nat.Prime p → (p ∣ W ↔ p = 2 ∨ p = 3 ∨ p ∈ L)) ∧ (∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ℓ ∣ W) ∧
    foldT5AggregateDiscrepancy (korial3AnchorPrimes hi q) L (korial3RawCofactorRailAt lo hi) <
      ((foldT5Denom L : ℤ) * ((twinCandidates W lo hi).card : ℤ) -
        (foldT5Numer L : ℤ) * ((∑ p₁ ∈ korial3AnchorPrimes hi q, (korial3RawCofactorRailAt lo hi p₁).card : ℕ) : ℤ)) +
      (foldT5Denom L : ℤ) * ((korial3BilateralSemiprimes W lo hi q).card : ℤ)

/-- Discharging `TwinGate4HeathBrownInterface` yields unbounded twin primes via `R15.1` + `R13.6` + `R10.6`. -/
theorem unbounded_twin_primes_of_twinGate4HeathBrownInterface {P_Siegel : Prop}
    (iface : TwinGate4HeathBrownInterface P_Siegel) :
    (∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p) ∧ (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k) := by
  refine unbounded_twin_primes_of_gate24_korial3_siegel_dichotomy P_Siegel (fun hP H => ?_) iface.no_siegel_branch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S_mm, χ, q, hi, L_mm, hχ, hq11, hhi, hLmm, _, hS, hnosplit, hG4B⟩ :=
    iface.siegel_g4_branch hP H
  have hpart := gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole S_mm hχ hq11 hhi (fun n hn => (hS n hn).2)
  set S_cls : ℕ → Finset ℕ := fun c => S_mm.filter (fun n => n % 210 = c)
  set S_cls_both : ℕ → Finset ℕ := fun c => (S_cls c).filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))
  set P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
  set InertSmall_cls_lo : ℕ → ℕ := fun c =>
    ∑ r ∈ P_inert_sq, (((S_cls c).filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
  set InertSmall_cls_hi : ℕ → ℕ := fun c =>
    ∑ r ∈ P_inert_sq, (((S_cls c).filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
  have hsum_lt : (∑ c ∈ mod210TwinAdmissible, (InertSmall_cls_lo c + InertSmall_cls_hi c)) <
      ∑ c ∈ mod210TwinAdmissible, ((S_cls c).card + (S_cls_both c).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hpart.2.2.2.2.1, ← hpart.2.2.2.2.2.1, ← hpart.2.2.1, ← hpart.2.2.2.1]
    exact lt_of_lt_of_le hG4B (Nat.add_le_add_right hLmm _)
  obtain ⟨c, hc_adm, hc_lt⟩ : ∃ c ∈ mod210TwinAdmissible, InertSmall_cls_lo c + InertSmall_cls_hi c < (S_cls c).card + (S_cls_both c).card := by
    by_contra hno; push Not at hno; exact absurd (Finset.sum_le_sum fun c hc => hno c hc) (not_le_of_gt hsum_lt)
  obtain ⟨n, hn_cls, hpn, hpn2⟩ := hpart.2.2.2.2.2.2.1 hnosplit c hc_adm hc_lt
  obtain ⟨hn_H, hn_q2, hn_hi, hχn, hχn2, hrough⟩ := hS n (Finset.mem_filter.mp hn_cls).1
  have hhi_div_lt : (hi + 2) / q < q ^ 2 := by
    rw [Nat.div_lt_iff_lt_mul (by linarith)]
    calc hi + 2 < q ^ 3 := hhi
      _ = q ^ 2 * q := by ring
  refine ⟨{n}, χ, q, hi, hχ, hhi, fun m hm => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hm]; exact ⟨hn_H, by nlinarith, hn_hi, hrough⟩
  · have hsum_zero : (∑ p ∈ (Finset.Icc q ((hi + 2) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1),
        ((({n} : Finset ℕ).filter (fun m => χ m = -1 ∧ χ (m + 2) = -1)).filter (fun m => p ∣ m ∨ p ∣ (m + 2))).card) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hqp, hp_le⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hp_lt_n : p < n := lt_of_le_of_lt hp_le (lt_of_lt_of_le hhi_div_lt hn_q2)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hd; rw [Finset.mem_singleton.mp (Finset.mem_filter.mp hm).1] at hd
      rcases hd with h1 | h2
      · rcases (Nat.dvd_prime hpn).mp h1 with rfl | rfl <;> linarith
      · rcases (Nat.dvd_prime hpn2).mp h2 with rfl | rfl <;> linarith
    have hcard1 : (({n} : Finset ℕ).filter (fun m => χ m = -1 ∧ χ (m + 2) = -1)).card = 1 := by
      rw [show ({n} : Finset ℕ).filter (fun m => χ m = -1 ∧ χ (m + 2) = -1) = {n} by
        ext m; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hχn, h ▸ hχn2⟩⟩, Finset.card_singleton]
    rw [hsum_zero, hcard1]; norm_num

-- SECTION 3: FORMAL `R5-GUARD-T3` ADVERSARIAL WITNESS & MASTER SUMMARY

/-- **`R5-GUARD-T3` (Adversarial Above-`√(hi + 2)` Prime-Splitting Obstruction):**
    If `χ p = 1` for every prime `p ∈ (√(hi + 2), hi + 2]` on a Korial-3 `(-1, -1)` shell `S_mm`,
    then every `n ∈ S_mm` is composite at BOTH `n` and `n + 2` (`TwinWinners = 0`, `S_bothComp = S_mm`,
    and when `SplitSmall = 0`, `InertSmall_lo = InertSmall_hi = S_mm.card` and `ratio = 1`). -/
theorem r5_guard_t3_adversarial_above_sqrt_obstruction
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi : ℕ} (hχ : IsDiscreteQuadChar χ) (hq2 : 2 ≤ q) (hhi : hi + 2 < q ^ 3)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2)))
    (h_adv_above : ∀ p : ℕ, Nat.sqrt (hi + 2) < p → p ≤ hi + 2 → Nat.Prime p → χ p = 1) :
    let TwinWinners := S_mm.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + 2))
    let S_bothComp := S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
    let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
    let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
    (∀ n ∈ S_mm, ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2)) ∧ TwinWinners.card = 0 ∧
    (∀ L_mm : ℕ, L_mm ≤ TwinWinners.card → L_mm = 0) ∧ S_bothComp.card = S_mm.card ∧
    ((∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + 2) → Nat.Prime p → χ p ≠ 1) →
      InertSmall_lo = S_mm.card ∧ InertSmall_hi = S_mm.card ∧
      InertSmall_lo + InertSmall_hi = S_mm.card + S_bothComp.card ∧
      (∀ L_mm : ℕ, L_mm ≤ S_mm.card → ¬ (InertSmall_lo + InertSmall_hi < L_mm + S_bothComp.card)) ∧
      (S_mm.Nonempty → ((InertSmall_lo + InertSmall_hi : ℚ) / (S_mm.card + S_bothComp.card : ℚ)) = 1)) := by
  dsimp only
  have hsqrt_lt_q2 : Nat.sqrt (hi + 2) < q ^ 2 := by
    by_contra hge
    have hsq := Nat.le_sqrt.mp (Nat.le_of_not_lt hge)
    have : q ^ 3 ≤ q ^ 2 * q ^ 2 := by nlinarith
    linarith
  have hboth_comp : ∀ n ∈ S_mm, ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2) := fun n hn => by
    obtain ⟨hn_q2, hn_hi, hχn, hχn2, _⟩ := hS n hn
    exact ⟨fun hpr => by have h1 := h_adv_above n (lt_of_lt_of_le hsqrt_lt_q2 hn_q2) (by linarith) hpr; rw [hχn] at h1; norm_num at h1,
      fun hpr => by have h1 := h_adv_above (n + 2) (by linarith) (by linarith) hpr; rw [hχn2] at h1; norm_num at h1⟩
  have htwin0 : (S_mm.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + 2))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro n hn ⟨hp1, _⟩; exact (hboth_comp n hn).1 hp1
  have hfeq : ∀ P : ℕ → Prop, (∀ n ∈ S_mm, P n) → S_mm.filter P = S_mm := fun P hP => by
    ext n; simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hP n h⟩⟩
  have hSlo_eq := hfeq (fun n => ¬ Nat.Prime n) (fun n hn => (hboth_comp n hn).1)
  have hShi_eq := hfeq (fun n => ¬ Nat.Prime (n + 2)) (fun n hn => (hboth_comp n hn).2)
  have hSboth_eq := hfeq (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2)) hboth_comp
  refine ⟨hboth_comp, htwin0, fun L_mm hL => by linarith, by convert congrArg Finset.card hSboth_eq, fun hnosplit => ?_⟩
  have hcons := korial3_gate4_exact_split_prime_conservation_and_quadratic_cov S_mm (gap := 2) hχ hhi
    (fun n hn => let ⟨hqn, hrest⟩ := hS n hn; ⟨by nlinarith, hrest⟩)
  have hbridge := (gate3b_gate4_korial3_origin_pinned_twin_survival_bridge S_mm (gap := 2) hχ hq2 hhi le_rfl hS).2 hnosplit
  have hlo : (∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
      ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card) = S_mm.card := by
    rw [← show _ = _ from hbridge.1]; convert hcons.1 using 1; exact (congrArg Finset.card (by convert hSlo_eq)).symm
  have hhi_card : (∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
      ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card) = S_mm.card := by
    rw [← show _ = _ from hbridge.2.1]; convert hcons.2.1 using 1; exact (congrArg Finset.card (by convert hShi_eq)).symm
  have hsum_eq : (∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
        ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card) +
      (∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
        ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card) =
      S_mm.card + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card := by
    calc _ = S_mm.card + S_mm.card := congrArg₂ (· + ·) hlo hhi_card
      _ = S_mm.card + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card :=
        congrArg (S_mm.card + ·) (congrArg Finset.card (by convert hSboth_eq)).symm
  refine ⟨hlo, hhi_card, hsum_eq, fun L_mm hL hlt => by linarith, fun hne => ?_⟩
  have hnum : (↑(∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
        ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card) : ℚ) +
      ↑(∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
        ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card) =
      ↑(S_mm.card + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card) := by
    norm_cast
  rw [hnum, ← Nat.cast_add]
  have hpos : (0 : ℚ) < ((S_mm.card + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_pos_left hne.card_pos _
  exact div_self hpos.ne'

/-- Master summary theorem exporting `GRH61a` (`1/42`, `dhContractDistinct`), `mod210TwinAdmissible` (`15`),
    `TwinGate4HeathBrownInterface → TP-∞`, and the `R5-GUARD-T3` adversarial obstruction witness. -/
theorem grh61a_twin_gate4_mod210_tight_summary :
    ((1 / 42 : ℝ) / (1 / 385 : ℝ) = 55 / 6 ∧ dhContractDistinct.c₁ / dhContractUnconditional.c₁ = 520 / 129 ∧
      dhContractDistinct.c₂ / dhContractUnconditional.c₂ = 25000000000000 ∧
      dhContractUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractUnconditional.c₁) < 474 / 10 ^ 19 ∧
      123 / 10 ^ 5 < dhContractDistinct.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinct.c₁)) ∧
    (mod210TwinAdmissible.card = 15 ∧
      (∀ q n : ℕ, 11 ≤ q → (∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) → n % 210 ∈ mod210TwinAdmissible)) ∧
    (∀ {P_Siegel : Prop}, TwinGate4HeathBrownInterface P_Siegel →
      (∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p) ∧ (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k)) ∧
    (∀ (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi : ℕ}, IsDiscreteQuadChar χ → 2 ≤ q → hi + 2 < q ^ 3 →
      (∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
        ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) →
      (∀ p : ℕ, Nat.sqrt (hi + 2) < p → p ≤ hi + 2 → Nat.Prime p → χ p = 1) →
      (S_mm.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + 2))).card = 0) :=
  ⟨⟨grh61a_dh_upgrade_ratios.1.1, grh61a_dh_upgrade_ratios.2.1, grh61a_dh_upgrade_ratios.2.2.1,
      grh61a_dh_upgrade_ratios.2.2.2.2.2.1, grh61a_dh_upgrade_ratios.2.2.2.2.2.2.1⟩,
    ⟨mod210TwinAdmissible_card_eq_15, fun _ _ hq hr => mem_mod210TwinAdmissible_of_rough11 hq hr⟩,
    fun iface => unbounded_twin_primes_of_twinGate4HeathBrownInterface iface,
    fun S_mm _ _ _ hχ hq2 hhi hS hadv => (r5_guard_t3_adversarial_above_sqrt_obstruction S_mm hχ hq2 hhi hS hadv).2.1⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4Mod210TightBridge
