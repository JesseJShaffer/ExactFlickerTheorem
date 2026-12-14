module

public import TwinPrimes.Research.Gate3InterChannelAndHigherMomentsPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3HigherMomentsInterChannelAndGate4Duality

open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr
open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovAndOnePrimeStep
open ExactFlickerTheorem.TwinPrimes.Research.Gate3HalfResonantAndFejerBounds
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SelbergMirrorDriftAndSuperLength
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity
open ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation

open ExactFlickerTheorem.TwinPrimes.Research.Gate3InterChannelAndHigherMomentsPrelims

@[expose] public section

attribute [local instance 10] Classical.propDecidable

export ExactFlickerTheorem.TwinPrimes.Research.Gate3InterChannelAndHigherMomentsPrelims
  (ftdmInterChannelCovInt
   windowCentralMomentInt
   ftdm_inter_channel_covariance_variance_and_slack_boost
   ftdm_frame_locked_parseval_pure_and_mixed_mode_split
   power_of_two_sum_ineq_and_higher_moment_zero_desert_bound
   ftdm_channel_selection_higher_moment_origin_bounds)

-- ============================================================================
-- SECTION 3 (GATE 4 & GATE 3 × GATE 4): UNIVERSAL CRT BASE SINGLE-HIT
--            INHERITANCE, SQUARE-IMMUNITY & KORIAL-3 SPLIT-INERT DUALITY
-- ============================================================================

/-- Helper: general 2-factor coprime CRT bijection for periodic `0/1` indicators `f₁` (`P₁`-periodic)
    and `f₂` (`P₂`-periodic) with `Nat.Coprime P₁ P₂`. -/
private theorem crt_two_factor_periodic_total_and_autocorr
    {P₁ P₂ : ℕ} (hP1 : 0 < P₁) (hP2 : 0 < P₂) (hcop : Nat.Coprime P₁ P₂)
    (f₁ f₂ : ℕ → ℕ)
    (hf1_per : ∀ j : ℕ, f₁ (j % P₁) = f₁ j) (hf2_per : ∀ j : ℕ, f₂ (j % P₂) = f₂ j) :
    let f12 := fun j => f₁ j * f₂ j
    periodicTotal (P₁ * P₂) f12 = periodicTotal P₁ f₁ * periodicTotal P₂ f₂ ∧
    ∀ d : ℕ, periodicAutocorr (P₁ * P₂) f12 d = periodicAutocorr P₁ f₁ d * periodicAutocorr P₂ f₂ d := by
  dsimp only
  have hprod_sum : ∀ (g₁ g₂ : ℕ → ℕ),
      (∀ j : ℕ, g₁ (j % P₁) = g₁ j) → (∀ j : ℕ, g₂ (j % P₂) = g₂ j) →
      (∑ j ∈ Finset.range (P₁ * P₂), g₁ j * g₂ j) =
        (∑ a ∈ Finset.range P₁, g₁ a) * (∑ b ∈ Finset.range P₂, g₂ b) := by
    intro g₁ g₂ hg1 hg2
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun j _ => (j % P₁, j % P₂)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hP1),
        Finset.mem_range.mpr (Nat.mod_lt j hP2)⟩
    · intro j1 hj1 j2 hj2 heq
      have hj1_lt : j1 < P₁ * P₂ := Finset.mem_range.mp hj1
      have hj2_lt : j2 < P₁ * P₂ := Finset.mem_range.mp hj2
      have hm1 : j1 ≡ j2 [MOD P₁] := congrArg Prod.fst heq
      have hm2 : j1 ≡ j2 [MOD P₂] := congrArg Prod.snd heq
      have hm12 : j1 ≡ j2 [MOD P₁ * P₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
      change j1 % (P₁ * P₂) = j2 % (P₁ * P₂) at hm12
      rwa [Nat.mod_eq_of_lt hj1_lt, Nat.mod_eq_of_lt hj2_lt] at hm12
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have ha_lt : a < P₁ := Finset.mem_range.mp ha
      have hb_lt : b < P₂ := Finset.mem_range.mp hb
      set cr := Nat.chineseRemainder hcop a b
      set c := cr.val % (P₁ * P₂)
      have hc_lt : c < P₁ * P₂ := Nat.mod_lt cr.val (Nat.mul_pos hP1 hP2)
      have hc1 : c % P₁ = a := by
        calc c % P₁ = cr.val % P₁ := Nat.mod_mod_of_dvd cr.val (dvd_mul_right P₁ P₂)
          _ = a % P₁ := cr.property.1
          _ = a := Nat.mod_eq_of_lt ha_lt
      have hc2 : c % P₂ = b := by
        calc c % P₂ = cr.val % P₂ := Nat.mod_mod_of_dvd cr.val (dvd_mul_left P₂ P₁)
          _ = b % P₂ := cr.property.2
          _ = b := Nat.mod_eq_of_lt hb_lt
      exact ⟨c, Finset.mem_range.mpr hc_lt, Prod.ext hc1 hc2⟩
    · intro j _
      dsimp only
      rw [hg1 j, hg2 j]
  refine ⟨hprod_sum f₁ f₂ hf1_per hf2_per, fun d => ?_⟩
  unfold periodicAutocorr
  have hterm : ∀ j : ℕ,
      (f₁ j * f₂ j) * (f₁ ((j + d) % (P₁ * P₂)) * f₂ ((j + d) % (P₁ * P₂))) =
      (f₁ j * f₁ ((j + d) % P₁)) * (f₂ j * f₂ ((j + d) % P₂)) := by
    intro j
    have h1 : f₁ ((j + d) % (P₁ * P₂)) = f₁ ((j + d) % P₁) := by
      rw [← hf1_per ((j + d) % (P₁ * P₂)), Nat.mod_mod_of_dvd _ (dvd_mul_right P₁ P₂)]
    have h2 : f₂ ((j + d) % (P₁ * P₂)) = f₂ ((j + d) % P₂) := by
      rw [← hf2_per ((j + d) % (P₁ * P₂)), Nat.mod_mod_of_dvd _ (dvd_mul_left P₂ P₁)]
    rw [h1, h2]; ring
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  refine hprod_sum (fun j => f₁ j * f₁ ((j + d) % P₁)) (fun j => f₂ j * f₂ ((j + d) % P₂)) ?_ ?_
  · intro j
    have hm : (j % P₁ + d) % P₁ = (j + d) % P₁ := by
      rw [Nat.add_mod (j % P₁) d P₁, Nat.mod_mod, ← Nat.add_mod]
    rw [hf1_per j, hm]
  · intro j
    have hm : (j % P₂ + d) % P₂ = (j + d) % P₂ := by
      rw [Nat.add_mod (j % P₂) d P₂, Nat.mod_mod, ← Nat.add_mod]
    rw [hf2_per j, hm]

/-- **`R12.5`:** Universal CRT Base Single-Hit Bisected Sub-Poisson Convex Inheritance:
    Generalizes `R9.1b` to **ANY `0/1` `P₁`-periodic base channel `f₁`** (covering Gate 3 wheels,
    Gate 4 single- and multi-character `(-1, -1)` channels, and Prime Species `(R5, R7)` channels simultaneously!)
    combined with ANY disjoint single-hit prime set `Q₂` (`Coprime P₁ P₂`, `step' * (L - 1) + g' < q`):
    1. Exact CRT period total `S₁₂ = S₁ * Tw₂` and multiplicative autocorrelation `C₁₂(d) = C₁(d) * C_{Q₂}(d)`;
    2. Exact Variance Inheritance: `Var(P₁ P₂, L, f₁₂) ≤ P₂ Tw₂^2 Var(P₁, L, f₁) + P₁^2 P₂ L S₁ Tw₂ (P₂ - Tw₂)`;
    3. Exact Sub-Poisson Slack Inheritance: `0 ≤ Slack(P₁, L, S₁, f₁) → 0 ≤ Slack(P₁ P₂, L, S₁ Tw₂, f₁₂)`! -/
theorem crt_general_periodic_base_single_hit_sub_poisson_inheritance
    (Q₂ : Finset ℕ) {P₁ c step' g' b₁ b₂ L : ℕ} (hP1 : 0 < P₁)
    (f₁ : ℕ → ℕ) (hf1_per : ∀ j : ℕ, f₁ (j % P₁) = f₁ j) (hf1_01 : ∀ j : ℕ, f₁ j = 0 ∨ f₁ j = 1)
    (hb : b₁ ≤ b₂) (hg : b₂ - b₁ = c * g') (hstep' : 0 < step')
    (hcop12 : Nat.Coprime P₁ (∏ q ∈ Q₂, q))
    (hQ2 : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime (c * step') q ∧ ¬ (q ∣ (b₂ - b₁)) ∧
      step' * (L - 1) + g' < q)
    (hne_g' : ∀ d ∈ Finset.Ico 1 L, step' * d ≠ g') :
    let step := c * step'
    let P₂ := ∏ q ∈ Q₂, q
    let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let f₂ := harmonicBothOpenInd Q₂ step b₁ b₂
    let f₁₂ := fun j => f₁ j * f₂ j
    let S₁ := periodicTotal P₁ f₁
    periodicTotal (P₁ * P₂) f₁₂ = S₁ * Tw₂ ∧
    (∀ d : ℕ, periodicAutocorr (P₁ * P₂) f₁₂ d =
      periodicAutocorr P₁ f₁ d * ∏ q ∈ Q₂, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)) ∧
    windowClippingVarianceInt (P₁ * P₂) L f₁₂ ≤
      (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f₁ +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (S₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) ∧
    (0 ≤ subPoissonSlackInt P₁ L S₁ f₁ →
      0 ≤ subPoissonSlackInt (P₁ * P₂) L (S₁ * Tw₂) f₁₂) := by
  dsimp only
  set step := c * step'
  set P₂ := ∏ q ∈ Q₂, q
  set Tw₂ := ∏ q ∈ Q₂, (q - 2)
  set f₂ := harmonicBothOpenInd Q₂ step b₁ b₂
  set f₁₂ : ℕ → ℕ := fun j => f₁ j * f₂ j
  set S₁ := periodicTotal P₁ f₁
  have hQ2_base : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) :=
    fun q hq => ⟨(hQ2 q hq).1, (hQ2 q hq).2.1, (hQ2 q hq).2.2.1, (hQ2 q hq).2.2.2.1⟩
  have hP2_pos : 0 < P₂ := Finset.prod_pos fun q hq => (hQ2 q hq).1.pos
  have hP12_pos : 0 < P₁ * P₂ := Nat.mul_pos hP1 hP2_pos
  have hf2_per : ∀ j : ℕ, f₂ (j % P₂) = f₂ j := by
    intro j; unfold f₂ harmonicBothOpenInd
    have hiff : (∀ q ∈ Q₂, ¬ (q ∣ (step * (j % P₂) + b₁)) ∧ ¬ (q ∣ (step * (j % P₂) + b₂))) ↔
        (∀ q ∈ Q₂, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) := by
      refine forall₂_congr fun q hq => ?_
      have hqP : q ∣ P₂ := Finset.dvd_prod_of_mem (fun x : ℕ => x) hq
      have hmq : (j % P₂) % q = j % q := Nat.mod_mod_of_dvd j hqP
      have hd1 : (q ∣ (step * (j % P₂) + b₁)) ↔ (q ∣ (step * j + b₁)) := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
          Nat.add_mod, Nat.mul_mod step (j % P₂), hmq, ← Nat.mul_mod, ← Nat.add_mod]
      have hd2 : (q ∣ (step * (j % P₂) + b₂)) ↔ (q ∣ (step * j + b₂)) := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
          Nat.add_mod, Nat.mul_mod step (j % P₂), hmq, ← Nat.mul_mod, ← Nat.add_mod]
      exact and_congr (not_congr hd1) (not_congr hd2)
    by_cases h : ∀ q ∈ Q₂, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))
    · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
    · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte]
  have hcrt := crt_two_factor_periodic_total_and_autocorr hP1 hP2_pos hcop12 f₁ f₂ hf1_per hf2_per
  have hSf2 : periodicTotal P₂ f₂ = Tw₂ :=
    (closed_form_harmonic_window_survival_and_zero_desert_criterion Q₂ (L := L) hb hQ2_base).1
  have htot12 : periodicTotal (P₁ * P₂) f₁₂ = S₁ * Tw₂ := by rw [hcrt.1, hSf2]
  have hac12 : ∀ d : ℕ, periodicAutocorr (P₁ * P₂) f₁₂ d =
      periodicAutocorr P₁ f₁ d * ∏ q ∈ Q₂, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d) := by
    intro d
    rw [hcrt.2 d, closed_form_crt_twin_autocorrelation Q₂ (step := step) (b₁ := b₁) (b₂ := b₂) (d := d) hb hQ2_base]
  -- Single-hit product bound for every d ∈ Ico 1 L: P₂ * C_{Q₂}(d) ≤ Tw₂^2!
  have hC2_le : ∀ d ∈ Finset.Ico 1 L,
      P₂ * (∏ q ∈ Q₂, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)) ≤ Tw₂ ^ 2 := by
    intro d hd
    have heq4 : (∏ q ∈ Q₂, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)) = ∏ q ∈ Q₂, (q - 4) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hcop_c : Nat.Coprime c q := (Nat.coprime_mul_iff_left.mp (hQ2 q hq).2.2.1).1
      rw [hg, gcd_reduced_single_hit_forbidden_count hstep' hcop_c (hQ2 q hq).2.2.2.2 hd (hne_g' d hd)]
    rw [heq4]
    dsimp only [P₂, Tw₂]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun q hq => ?_
    exact le_of_lt (crt_autocorr_generic_anti_bunching_and_resonance_laws (hQ2 q hq).2.1).1.2
  -- Variance inheritance via R5.3 exact Fubini autocorrelation expansion!
  have hf12_01 : ∀ j < P₁ * P₂, f₁₂ j = 0 ∨ f₁₂ j = 1 := by
    intro j _
    dsimp only [f₁₂, f₂, harmonicBothOpenInd]
    rcases hf1_01 j with h | h <;> split_ifs <;> simp [h]
  have hR53_1 := sliding_window_mean_variance_and_autocorr_identity (L := L) hP1 f₁ (fun j _ => hf1_01 j)
  have hR53_12 := sliding_window_mean_variance_and_autocorr_identity (L := L) hP12_pos f₁₂ hf12_01
  have hvar1 : windowClippingVarianceInt P₁ L f₁ =
      (P₁ : ℤ) ^ 2 * ((L : ℤ) * (S₁ : ℤ) + 2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (periodicAutocorr P₁ f₁ d : ℤ)) -
      (P₁ : ℤ) * ((L : ℤ) * (S₁ : ℤ)) ^ 2 := by
    rw [hR53_1.2.2.1]
    have hsq1 : (∑ a ∈ Finset.range P₁, (slidingWindowCount P₁ L f₁ a : ℤ) ^ 2) =
        (L : ℤ) * (S₁ : ℤ) + 2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (periodicAutocorr P₁ f₁ d : ℤ) := by
      exact_mod_cast hR53_1.2.2.2
    rw [hsq1]
  have hvar12 : windowClippingVarianceInt (P₁ * P₂) L f₁₂ =
      ((P₁ * P₂ : ℕ) : ℤ) ^ 2 * ((L : ℤ) * (periodicTotal (P₁ * P₂) f₁₂ : ℤ) +
        2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (periodicAutocorr (P₁ * P₂) f₁₂ d : ℤ)) -
      ((P₁ * P₂ : ℕ) : ℤ) * ((L : ℤ) * (periodicTotal (P₁ * P₂) f₁₂ : ℤ)) ^ 2 := by
    rw [hR53_12.2.2.1]
    have hsq12 : (∑ a ∈ Finset.range (P₁ * P₂), (slidingWindowCount (P₁ * P₂) L f₁₂ a : ℤ) ^ 2) =
        (L : ℤ) * (periodicTotal (P₁ * P₂) f₁₂ : ℤ) +
        2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (periodicAutocorr (P₁ * P₂) f₁₂ d : ℤ) := by
      exact_mod_cast hR53_12.2.2.2
    rw [hsq12]
  have hsum_le : (P₂ : ℤ) * (∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (periodicAutocorr (P₁ * P₂) f₁₂ d : ℤ)) ≤
      (Tw₂ : ℤ) ^ 2 * (∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (periodicAutocorr P₁ f₁ d : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [hac12 d, Nat.cast_mul]
    have hle_z : (P₂ : ℤ) * ((∏ q ∈ Q₂, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d) : ℕ) : ℤ) ≤
        (Tw₂ : ℤ) ^ 2 := by exact_mod_cast hC2_le d hd
    have hcoeff_nn : (0 : ℤ) ≤ ((L - d : ℕ) : ℤ) * (periodicAutocorr P₁ f₁ d : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hle_z hcoeff_nn
    linarith
  have hvar_ineq : windowClippingVarianceInt (P₁ * P₂) L f₁₂ ≤
      (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f₁ +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (S₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) := by
    rw [hvar12, hvar1, htot12]
    have h1 : (0 : ℤ) ≤ 2 * (P₁ : ℤ) ^ 2 * (P₂ : ℤ) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hsum_le h1
    push_cast
    linarith
  refine ⟨htot12, hac12, hvar_ineq, fun hslack => ?_⟩
  unfold subPoissonSlackInt at hslack ⊢
  have hvar1_le : windowClippingVarianceInt P₁ L f₁ ≤ (P₁ : ℤ) ^ 2 * (L : ℤ) * (S₁ : ℤ) := by linarith
  have hfac_nn : (0 : ℤ) ≤ (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hvar1_le hfac_nn
  have hcomb : windowClippingVarianceInt (P₁ * P₂) L f₁₂ ≤
      (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (S₁ : ℤ)) +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (S₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) := by linarith
  have hrew : (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (S₁ : ℤ)) +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (S₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) =
      ((P₁ * P₂ : ℕ) : ℤ) ^ 2 * (L : ℤ) * ((S₁ * Tw₂ : ℕ) : ℤ) := by push_cast; ring
  linarith

/-- **`R12.6`:** Gate 3 × Gate 4 Sharp `3L` Single-Hit Sub-Poisson Inheritance on the `(-1, -1)` Character Channel:
    Instantiates `R12.5` + `R11.7` on `6k ± 1` (`step = 6, b₁ = 5, b₂ = 7`):
    for ANY prime quadratic character `IsPrimeQuadChar D χ` (`D ≥ 7`, `D ∉ Q₁ ∪ Q₂`) and ANY disjoint
    single-hit tail `Q₂` with `3 * L ≤ q + 1`, sub-Poisson slack on `(Q₁, χ_D = --)` propagates
    unconditionally to `(Q₁ ∪ Q₂, χ_D = --)` FOREVER (validating Probe 20A `18/18` cases)! -/
theorem gate4_character_channel_half_resonant_core_sub_poisson_inheritance
    (Q₁ Q₂ : Finset ℕ) {D L : ℕ} {χ : ℕ → ℤ}
    (hχ : IsPrimeQuadChar D χ) (hD7 : 7 ≤ D) (hdisj : Disjoint Q₁ Q₂)
    (hDn1 : D ∉ Q₁) (hDn2 : D ∉ Q₂)
    (hQ1 : ∀ q ∈ Q₁, Nat.Prime q ∧ 5 ≤ q)
    (hQ2 : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ 3 * L ≤ q + 1) :
    let P₁ := D * (∏ q ∈ Q₁, q)
    let P₂ := ∏ q ∈ Q₂, q
    let S₁ := (charChannelResidues D 6 5 7 χ (-1) (-1)).card * (∏ q ∈ Q₁, (q - 2))
    let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let f₁ : ℕ → ℕ := fun j =>
      if harmonicBothOpenInd Q₁ 6 5 7 j = 1 ∧ χ (6 * j + 5) = -1 ∧ χ (6 * j + 7) = -1 then 1 else 0
    let f₁₂ : ℕ → ℕ := fun j => f₁ j * harmonicBothOpenInd Q₂ 6 5 7 j
    periodicTotal (P₁ * P₂) f₁₂ = S₁ * Tw₂ ∧
    (0 ≤ subPoissonSlackInt P₁ L S₁ f₁ →
      0 ≤ subPoissonSlackInt (P₁ * P₂) L (S₁ * Tw₂) f₁₂) := by
  dsimp only
  set P₁ := D * (∏ q ∈ Q₁, q)
  set P₂ := ∏ q ∈ Q₂, q
  set S₁ := (charChannelResidues D 6 5 7 χ (-1) (-1)).card * (∏ q ∈ Q₁, (q - 2))
  set Tw₂ := ∏ q ∈ Q₂, (q - 2)
  set f₁ : ℕ → ℕ := fun j =>
    if harmonicBothOpenInd Q₁ 6 5 7 j = 1 ∧ χ (6 * j + 5) = -1 ∧ χ (6 * j + 7) = -1 then 1 else 0
  have hcop6 : ∀ q : ℕ, Nat.Prime q → 5 ≤ q → Nat.Coprime 6 q ∧ ¬ (q ∣ (7 - 5)) := by
    intro q hq hq5
    have hne2 : q ≠ 2 := by linarith
    have hne3 : q ≠ 3 := by linarith
    have hc2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hne2)
    have hc3 : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm hne3)
    have hc6 : Nat.Coprime 6 q := by rw [show (6 : ℕ) = 2 * 3 by norm_num]; exact hc2.mul_left hc3
    have hnd2 : ¬ (q ∣ 2) := fun hd => by linarith [Nat.le_of_dvd (by norm_num : 0 < 2) hd]
    exact ⟨hc6, hnd2⟩
  have hQ1_full : ∀ q ∈ Q₁, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime 6 q ∧ ¬ (q ∣ (7 - 5)) :=
    fun q hq => ⟨(hQ1 q hq).1, (hQ1 q hq).2, (hcop6 q (hQ1 q hq).1 (hQ1 q hq).2).1,
      (hcop6 q (hQ1 q hq).1 (hQ1 q hq).2).2⟩
  have hD_full := hcop6 D hχ.hprime (by linarith)
  have hS1_eq : periodicTotal P₁ f₁ = S₁ :=
    (gate3_gate4_crt_character_channel_supply_and_nonzero_lag_deficit
      Q₁ hχ hDn1 hD7 (by norm_num : 5 ≤ 7) hD_full.1 hD_full.2 hQ1_full).1
  have hP1_pos : 0 < P₁ :=
    Nat.mul_pos hχ.hprime.pos (Finset.prod_pos fun q hq => (hQ1 q hq).1.pos)
  have hcop12 : Nat.Coprime P₁ P₂ := by
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : D ≠ q := fun h => hDn2 (h ▸ hq)
      exact (Nat.coprime_primes hχ.hprime (hQ2 q hq).1).mpr hne
    · refine Nat.Coprime.prod_left fun q1 hq1 => Nat.Coprime.prod_right fun q2 hq2 => ?_
      have hne : q1 ≠ q2 := Finset.disjoint_left.mp hdisj hq1 ∘ (· ▸ hq2)
      exact (Nat.coprime_primes (hQ1 q1 hq1).1 (hQ2 q2 hq2).1).mpr hne
  have hf1_per : ∀ j : ℕ, f₁ (j % P₁) = f₁ j := by
    intro j; dsimp only [f₁]
    have hD_dvd : D ∣ P₁ := dvd_mul_right D _
    have hQ1_dvd : ∀ q ∈ Q₁, q ∣ P₁ := fun q hq =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) hq) D
    have hχ1 : χ (6 * (j % P₁) + 5) = χ (6 * j + 5) := by
      rw [← hχ.hper (6 * (j % P₁) + 5), ← hχ.hper (6 * j + 5)]
      congr 1; rw [Nat.add_mod, Nat.mul_mod 6 (j % P₁), Nat.mod_mod_of_dvd j hD_dvd,
        ← Nat.mul_mod, ← Nat.add_mod]
    have hχ2 : χ (6 * (j % P₁) + 7) = χ (6 * j + 7) := by
      rw [← hχ.hper (6 * (j % P₁) + 7), ← hχ.hper (6 * j + 7)]
      congr 1; rw [Nat.add_mod, Nat.mul_mod 6 (j % P₁), Nat.mod_mod_of_dvd j hD_dvd,
        ← Nat.mul_mod, ← Nat.add_mod]
    have hopen : harmonicBothOpenInd Q₁ 6 5 7 (j % P₁) = harmonicBothOpenInd Q₁ 6 5 7 j := by
      unfold harmonicBothOpenInd
      have hiff : (∀ q ∈ Q₁, ¬ (q ∣ (6 * (j % P₁) + 5)) ∧ ¬ (q ∣ (6 * (j % P₁) + 7))) ↔
          (∀ q ∈ Q₁, ¬ (q ∣ (6 * j + 5)) ∧ ¬ (q ∣ (6 * j + 7))) := by
        refine forall₂_congr fun q hq => ?_
        have hmq : (j % P₁) % q = j % q := Nat.mod_mod_of_dvd j (hQ1_dvd q hq)
        have hd1 : (q ∣ (6 * (j % P₁) + 5)) ↔ (q ∣ (6 * j + 5)) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
            Nat.add_mod, Nat.mul_mod 6 (j % P₁), hmq, ← Nat.mul_mod, ← Nat.add_mod]
        have hd2 : (q ∣ (6 * (j % P₁) + 7)) ↔ (q ∣ (6 * j + 7)) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
            Nat.add_mod, Nat.mul_mod 6 (j % P₁), hmq, ← Nat.mul_mod, ← Nat.add_mod]
        exact and_congr (not_congr hd1) (not_congr hd2)
      by_cases h : ∀ q ∈ Q₁, ¬ (q ∣ (6 * j + 5)) ∧ ¬ (q ∣ (6 * j + 7))
      · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
      · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte]
    rw [hopen, hχ1, hχ2]
  have hf1_01 : ∀ j : ℕ, f₁ j = 0 ∨ f₁ j = 1 := by
    intro j; dsimp only [f₁]; split_ifs <;> simp
  have hQ2_spec : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime (2 * 3) q ∧ ¬ (q ∣ (7 - 5)) ∧
      3 * (L - 1) + 1 < q := by
    intro q hq
    obtain ⟨hq_pr, hq5, h3L⟩ := hQ2 q hq
    have hc := hcop6 q hq_pr hq5
    have hcut : 3 * (L - 1) + 1 < q := by
      rcases Nat.eq_zero_or_pos L with rfl | hLpos
      · simp; linarith
      · have := Nat.sub_add_cancel hLpos; linarith
    exact ⟨hq_pr, hq5, hc.1, hc.2, hcut⟩
  have hne_g' : ∀ d ∈ Finset.Ico 1 L, 3 * d ≠ 1 := by
    intro d hd; have := (Finset.mem_Ico.mp hd).1; linarith
  have hres := crt_general_periodic_base_single_hit_sub_poisson_inheritance Q₂ (c := 2) (step' := 3)
    (g' := 1) (b₁ := 5) (b₂ := 7) (L := L) hP1_pos f₁ hf1_per hf1_01 (by norm_num) (by norm_num)
    (by norm_num) hcop12 hQ2_spec hne_g'
  rw [hS1_eq] at hres
  exact ⟨hres.1, hres.2.2.2⟩

/-- **`R12.7`:** Korial-3 Gate 4 Square-Immunity, Exact Split–Inert Duality & `≤ √(hi + gap)` Bisection:
    Deepens `R11.6` on Korial-3 `[q^2, q^3)` for ANY `IsDiscreteQuadChar χ` and ANY `S_mm` (`χ n = χ (n+gap) = -1`):
    1. **Universal Bilateral Square-Immunity:** `∀ n ∈ S_mm, (∀ m, n ≠ m * m) ∧ (∀ m, n + gap ≠ m * m)`;
    2. **Exact Korial-3 Split–Inert Duality (BOTH rails!):**
       `∑_{p ∈ P_split} |{n ∈ S_mm : p ∣ n}| = |S_lo_comp| = ∑_{r ∈ P_inert} |{n ∈ S_mm : r ∣ n}|`
       (and identically for `n + gap`!);
    3. **Exact `≤ √(hi + gap)` SplitSmall + InertSmall Bisection:**
       every composite `n ∈ S_lo_comp` has `n.minFac` in EITHER `P_split_sq` (`p ≤ √(hi+gap), χ p = 1`)
       OR `P_inert_sq` (`r ≤ √(hi+gap), χ r = -1`), giving:
       `S_lo_comp.card = ∑_{p ∈ P_split_sq} |{n ∈ S_lo_comp : n.minFac = p}| + ∑_{r ∈ P_inert_sq} |{n ∈ S_lo_comp : n.minFac = r}|`
       (and `P_split_sq = ∅ ⇒ SplitSmall = 0`, matching Probe 20B!)! -/
theorem korial3_gate4_square_immunity_split_inert_duality_and_sqrt_bisection
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi gap : ℕ} (hχ : IsDiscreteQuadChar χ)
    (hq2 : 2 ≤ q) (hhi : hi + gap < q ^ 3)
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + gap) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + gap))) :
    let P_split := (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1)
    let P_inert := (Finset.Icc q ((hi + gap) / q)).filter (fun r => Nat.Prime r ∧ χ r = -1)
    let P_split_sq := (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun p => Nat.Prime p ∧ χ p = 1)
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χ r = -1)
    let S_lo_comp := S_mm.filter (fun n => ¬ Nat.Prime n)
    let S_hi_comp := S_mm.filter (fun n => ¬ Nat.Prime (n + gap))
    (∀ n ∈ S_mm, (∀ m : ℕ, n ≠ m * m) ∧ (∀ m : ℕ, n + gap ≠ m * m)) ∧
    ((∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ n)).card) = S_lo_comp.card ∧
     (∑ r ∈ P_inert, (S_mm.filter (fun n => r ∣ n)).card) = S_lo_comp.card) ∧
    ((∑ p ∈ P_split, (S_mm.filter (fun n => p ∣ (n + gap))).card) = S_hi_comp.card ∧
     (∑ r ∈ P_inert, (S_mm.filter (fun n => r ∣ (n + gap))).card) = S_hi_comp.card) ∧
    S_lo_comp.card =
      (∑ p ∈ P_split_sq, (S_lo_comp.filter (fun n => n.minFac = p)).card) +
      (∑ r ∈ P_inert_sq, (S_lo_comp.filter (fun n => n.minFac = r)).card) ∧
    S_hi_comp.card =
      (∑ p ∈ P_split_sq, (S_hi_comp.filter (fun n => (n + gap).minFac = p)).card) +
      (∑ r ∈ P_inert_sq, (S_hi_comp.filter (fun n => (n + gap).minFac = r)).card) := by
  dsimp only
  set P_split := (Finset.Icc q ((hi + gap) / q)).filter (fun p => Nat.Prime p ∧ χ p = 1)
  set P_inert := (Finset.Icc q ((hi + gap) / q)).filter (fun r => Nat.Prime r ∧ χ r = -1)
  set P_split_sq := (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun p => Nat.Prime p ∧ χ p = 1)
  set P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + gap))).filter (fun r => Nat.Prime r ∧ χ r = -1)
  set S_lo_comp := S_mm.filter (fun n => ¬ Nat.Prime n)
  set S_hi_comp := S_mm.filter (fun n => ¬ Nat.Prime (n + gap))
  have hq_pos : 0 < q := by linarith
  have hq2_ge4 : 2 ≤ q ^ 2 := by nlinarith
  have hdiv_lt : (hi + gap) / q < q ^ 2 :=
    (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [show q ^ 2 * q = q ^ 3 by ring]; exact hhi)
  -- Part 1: Universal square-immunity (χ(m * m) = (χ m)^2 ∈ {0, 1} ≠ -1!)
  have hno_sq : ∀ z : ℕ, χ z = -1 → ∀ m : ℕ, z ≠ m * m := by
    intro z hχz m hsq
    rw [hsq, hχ.2.1 m m] at hχz
    rcases hχ.2.2 m with h | h | h <;> rw [h] at hχz <;> norm_num at hχz
  have hsq_imm : ∀ n ∈ S_mm, (∀ m : ℕ, n ≠ m * m) ∧ (∀ m : ℕ, n + gap ≠ m * m) := fun n hn =>
    ⟨hno_sq n (hS n hn).2.2.1, hno_sq (n + gap) (hS n hn).2.2.2.1⟩
  -- Part 2a: Split-prime half directly from R11.6!
  have hS_base : ∀ n ∈ S_mm, 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + gap) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + gap)) := fun n hn =>
    ⟨le_trans hq2_ge4 (hS n hn).1, (hS n hn).2⟩
  have hR116 := korial3_gate4_exact_split_prime_conservation_and_quadratic_cov S_mm hχ hhi hS_base
  -- Helper: Unique INERT prime factor for any q-rough composite z ∈ [q^2, hi + gap] with χ z = -1
  have huniq_inert : ∀ z : ℕ, 2 ≤ z → z ≤ hi + gap → χ z = -1 → ¬ Nat.Prime z →
      (∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ z)) →
      ∃ r : ℕ, Nat.Prime r ∧ q ≤ r ∧ r ≤ (hi + gap) / q ∧ r ∣ z ∧ χ r = -1 ∧
        ∀ r' : ℕ, Nat.Prime r' → r' ∣ z → χ r' = -1 → r' = r := by
    intro z hz2 hz_hi hχz hnp hrough
    have hsemi : IsRoughSemiprime q z :=
      (cubeRoot_rough_prime_xor_semiprime hz2 (by linarith) hrough).1.resolve_left hnp
    obtain ⟨p₁, p₂, hp1, hp2, hqp1, hp12, hz_eq⟩ := hsemi
    have hmul : χ p₁ * χ p₂ = -1 := by rw [← hχ.2.1 p₁ p₂, ← hz_eq]; exact hχz
    have hcases : (χ p₁ = 1 ∧ χ p₂ = -1) ∨ (χ p₁ = -1 ∧ χ p₂ = 1) := by
      rcases hχ.2.2 p₁ with h1 | h1 | h1 <;> rcases hχ.2.2 p₂ with h2 | h2 | h2 <;>
        rw [h1, h2] at hmul <;> norm_num at hmul
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
    have hp1_le : p₁ ≤ (hi + gap) / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by
      have hqp2 : q ≤ p₂ := le_trans hqp1 hp12
      exact le_trans (Nat.mul_le_mul_left p₁ hqp2) (hz_eq ▸ hz_hi))
    have hp2_le : p₂ ≤ (hi + gap) / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by
      exact le_trans (Nat.mul_le_mul_left p₂ hqp1) (by rw [mul_comm]; exact hz_eq ▸ hz_hi))
    have hdvd_eq : ∀ r' : ℕ, Nat.Prime r' → r' ∣ z → r' = p₁ ∨ r' = p₂ := by
      intro r' hr' hd; rw [hz_eq] at hd
      rcases hr'.dvd_mul.mp hd with h1 | h2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr' hp1).mp h1)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr' hp2).mp h2)
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨p₂, hp2, le_trans hqp1 hp12, hp2_le, ⟨p₁, by rw [mul_comm]; exact hz_eq⟩, h2,
        fun r' hr' hd hχr' => ?_⟩
      rcases hdvd_eq r' hr' hd with rfl | rfl
      · rw [h1] at hχr'; norm_num at hχr'
      · rfl
    · refine ⟨p₁, hp1, hqp1, hp1_le, ⟨p₂, hz_eq⟩, h1, fun r' hr' hd hχr' => ?_⟩
      rcases hdvd_eq r' hr' hd with rfl | rfl
      · rfl
      · rw [h2] at hχr'; norm_num at hχr'
  -- Helper: inert prime fiber sum equals composite count on any Korial-3 rail `rail : ℕ → ℕ`!
  have hinert_rail : ∀ (rail : ℕ → ℕ),
      (∀ n ∈ S_mm, q ^ 2 ≤ rail n ∧ rail n ≤ hi + gap ∧ χ (rail n) = -1 ∧
        ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ rail n)) →
      (∑ r ∈ P_inert, (S_mm.filter (fun n => r ∣ rail n)).card) =
        (S_mm.filter (fun n => ¬ Nat.Prime (rail n))).card := by
    intro rail hrail
    have hdisj : Set.PairwiseDisjoint (P_inert : Set ℕ) (fun r => S_mm.filter (fun n => r ∣ rail n)) := by
      intro r1 hr1 r2 hr2 hne
      refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
      obtain ⟨hnS, hd1⟩ := Finset.mem_filter.mp hn1
      obtain ⟨_, hd2⟩ := Finset.mem_filter.mp hn2
      obtain ⟨hr_ge, hr_hi, hχr, hrough⟩ := hrail n hnS
      obtain ⟨hr1_icc, hr1_pr, hχ1⟩ := Finset.mem_filter.mp hr1
      obtain ⟨_, hr2_pr, hχ2⟩ := Finset.mem_filter.mp hr2
      have hr1_lt : r1 < rail n := lt_of_le_of_lt (Finset.mem_Icc.mp hr1_icc).2 (lt_of_lt_of_le hdiv_lt hr_ge)
      have hnp : ¬ Nat.Prime (rail n) := fun hpr => by
        have heq := (Nat.prime_dvd_prime_iff_eq hr1_pr hpr).mp hd1
        linarith
      obtain ⟨r0, _, _, _, _, _, huniq⟩ :=
        huniq_inert (rail n) (le_trans hq2_ge4 hr_ge) hr_hi hχr hnp hrough
      exact hne ((huniq r1 hr1_pr hd1 hχ1).trans (huniq r2 hr2_pr hd2 hχ2).symm)
    have hunion : P_inert.biUnion (fun r => S_mm.filter (fun n => r ∣ rail n)) =
        S_mm.filter (fun n => ¬ Nat.Prime (rail n)) := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨r, hr, hnS, hd⟩
        obtain ⟨hr_icc, hr_pr, _⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr_ge, _, _, _⟩ := hrail n hnS
        have hr_lt : r < rail n := lt_of_le_of_lt (Finset.mem_Icc.mp hr_icc).2 (lt_of_lt_of_le hdiv_lt hr_ge)
        exact ⟨hnS, fun hpr => by linarith [(Nat.prime_dvd_prime_iff_eq hr_pr hpr).mp hd]⟩
      · rintro ⟨hnS, hnp⟩
        obtain ⟨hr_ge, hr_hi, hχr, hrough⟩ := hrail n hnS
        obtain ⟨r, hr_pr, hqr, hr_le, hr_dvd, hχr', _⟩ :=
          huniq_inert (rail n) (le_trans hq2_ge4 hr_ge) hr_hi hχr hnp hrough
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqr, hr_le⟩, hr_pr, hχr'⟩, hnS, hr_dvd⟩
    rw [← Finset.card_biUnion hdisj, hunion]
  -- Helper: exact `≤ √(hi + gap)` SplitSmall + InertSmall minFac partition on any Korial-3 rail!
  have hsqrt_rail : ∀ (rail : ℕ → ℕ),
      (∀ n ∈ S_mm, q ^ 2 ≤ rail n ∧ rail n ≤ hi + gap ∧ χ (rail n) = -1 ∧
        ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ rail n)) →
      let S_comp := S_mm.filter (fun n => ¬ Nat.Prime (rail n))
      S_comp.card =
        (∑ p ∈ P_split_sq, (S_comp.filter (fun n => (rail n).minFac = p)).card) +
        (∑ r ∈ P_inert_sq, (S_comp.filter (fun n => (rail n).minFac = r)).card) := by
    intro rail hrail
    dsimp only
    set S_comp := S_mm.filter (fun n => ¬ Nat.Prime (rail n))
    have hdisj_sq : Disjoint P_split_sq P_inert_sq := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have hc1 := (Finset.mem_filter.mp h1).2.2
      have hc2 := (Finset.mem_filter.mp h2).2.2
      rw [hc1] at hc2; norm_num at hc2
    rw [← Finset.sum_union hdisj_sq]
    have hmap_in : ∀ n ∈ S_comp, (rail n).minFac ∈ P_split_sq ∪ P_inert_sq := by
      intro n hn
      obtain ⟨hnS, hnp⟩ := Finset.mem_filter.mp hn
      obtain ⟨hr_ge, hr_hi, hχr, hrough⟩ := hrail n hnS
      have h2 : 2 ≤ rail n := le_trans hq2_ge4 hr_ge
      have hmf_pr : Nat.Prime (rail n).minFac := Nat.minFac_prime (by linarith)
      have hmf_dvd : (rail n).minFac ∣ rail n := Nat.minFac_dvd (rail n)
      have hmf_ge : q ≤ (rail n).minFac := by
        by_contra hlt
        exact hrough _ (lt_of_not_ge hlt) hmf_pr hmf_dvd
      have hmf_sq : (rail n).minFac * (rail n).minFac ≤ hi + gap := by
        have hs := Nat.minFac_sq_le_self (by linarith : 0 < rail n) hnp
        rw [sq] at hs; exact le_trans hs hr_hi
      have hmf_le_sqrt : (rail n).minFac ≤ Nat.sqrt (hi + gap) := Nat.le_sqrt.mpr hmf_sq
      have hχ_nz : χ (rail n).minFac ≠ 0 := by
        intro h0
        obtain ⟨c, hc⟩ := hmf_dvd
        have hz : χ (rail n) = 0 := by rw [hc, hχ.2.1, h0, zero_mul]
        rw [hχr] at hz; norm_num at hz
      rcases hχ.2.2 (rail n).minFac with hneg | h0 | hpos
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmf_ge, hmf_le_sqrt⟩, hmf_pr, hneg⟩)
      · exact False.elim (hχ_nz h0)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmf_ge, hmf_le_sqrt⟩, hmf_pr, hpos⟩)
    exact Finset.card_eq_sum_card_fiberwise fun n hn => Finset.mem_coe.mpr (hmap_in n hn)
  have hlo_spec : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi + gap ∧ χ n = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) := fun n hn => by
    obtain ⟨hqn, hnhi, hχ1, _, hrough⟩ := hS n hn
    exact ⟨hqn, by linarith, hχ1, fun ℓ hℓ hp => (hrough ℓ hℓ hp).1⟩
  have hhi_spec : ∀ n ∈ S_mm, q ^ 2 ≤ n + gap ∧ n + gap ≤ hi + gap ∧ χ (n + gap) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ (n + gap)) := fun n hn => by
    obtain ⟨hqn, hnhi, _, hχ2, hrough⟩ := hS n hn
    exact ⟨by linarith, by linarith, hχ2, fun ℓ hℓ hp => (hrough ℓ hℓ hp).2⟩
  exact ⟨hsq_imm, ⟨hR116.1, hinert_rail (fun n => n) hlo_spec⟩,
    ⟨hR116.2.1, hinert_rail (fun n => n + gap) hhi_spec⟩,
    hsqrt_rail (fun n => n) hlo_spec, hsqrt_rail (fun n => n + gap) hhi_spec⟩

end


end ExactFlickerTheorem.TwinPrimes.Research.Gate3HigherMomentsInterChannelAndGate4Duality
