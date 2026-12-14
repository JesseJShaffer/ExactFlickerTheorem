module

public import TwinPrimes.Research.Gate3CrossRailCovPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovAndOnePrimeStep

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr

open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovPrelims

@[expose] public section

attribute [local instance 10] Classical.propDecidable

export ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovPrelims
  (crossRailAutocorrPlus
   crossRailAutocorrMinus
   windowBilateralCovInt
   crossRailWindowCovInt
   closed_form_crt_cross_rail_autocorrelations
   sliding_window_cross_product_autocorr_identity
   window_bilateral_covariance_exact_period_sum_and_zero_drift)

-- ============================================================================
-- SECTION 3: POPULATION-COVARIANCE BRIDGE & SINGLE-RAIL BISECTED INHERITANCE
-- ============================================================================

/-- **`R8.5`:** Exact Population-Covariance Bridge, Cross-Rail AM-GM Variance Bound, and
    Unconditional `R4.5` Anti-Synchronization Floor on Window-Clipped Bilateral Covariance:
    1. `Var_single(fM) = Var_single(fP)`;
    2. **Exact Bridge:** `P^2 * ∑_{a < P} Δ_corr(a) = P * L^2 * (P * Tw - φ^2) - Cov_a(N_M, N_P)`;
    3. **AM-GM Sandwich:** `|Cov_a(N_M, N_P)| ≤ Var_single(L; Q)`;
    4. **Unconditional `R4.5` Floor:**
       `4 * P^2 * ∑_{a < P} Δ_corr(a) ≥ -P * L^2 * φ^2 - 4 * Var_single(L; Q)` (strict `>` if `0 < L`)! -/
theorem window_bilateral_cov_population_bridge_and_single_rail_bound
    (Q : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Phi := ∏ q ∈ Q, (q - 1)
    let Tw := ∏ q ∈ Q, (q - 2)
    let fM := harmonicSingleOpenInd Q step b₁
    let fP := harmonicSingleOpenInd Q step b₂
    let fTw := harmonicBothOpenInd Q step b₁ b₂
    windowClippingVarianceInt P L fM = windowClippingVarianceInt P L fP ∧
    (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) =
      (P : ℤ) * (L : ℤ) ^ 2 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2) -
        crossRailWindowCovInt P L fM fP ∧
    -windowClippingVarianceInt P L fM ≤ crossRailWindowCovInt P L fM fP ∧
    crossRailWindowCovInt P L fM fP ≤ windowClippingVarianceInt P L fM ∧
    (-(P : ℤ) * (L : ℤ) ^ 2 * (Phi : ℤ) ^ 2 - 4 * windowClippingVarianceInt P L fM ≤
      4 * (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a)) ∧
    (0 < L → -(P : ℤ) * (L : ℤ) ^ 2 * (Phi : ℤ) ^ 2 - 4 * windowClippingVarianceInt P L fM <
      4 * (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a)) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Phi := ∏ q ∈ Q, (q - 1)
  set Tw := ∏ q ∈ Q, (q - 2)
  set fM := harmonicSingleOpenInd Q step b₁
  set fP := harmonicSingleOpenInd Q step b₂
  set fTw := harmonicBothOpenInd Q step b₁ b₂
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hQ3 : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q :=
    fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1⟩
  have hSf_single : ∀ b : ℕ, periodicTotal P (harmonicSingleOpenInd Q step b) = Phi := by
    intro b
    have hcf : periodicTotal P (harmonicSingleOpenInd Q step b) =
        ((Finset.range P).filter (fun j => ∀ q ∈ Q, ¬ (q ∣ (step * j + b)))).card := by
      unfold periodicTotal harmonicSingleOpenInd; rw [Finset.card_filter]
    rw [hcf]
    have hper : ∀ q ∈ Q, ∀ j : ℕ, (¬ (q ∣ (step * j + b))) ↔ (¬ (q ∣ (step * (j % q) + b))) := by
      intro q _ j; refine not_congr ?_
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * j) b q, Nat.mul_mod step j q,
        Nat.add_mod (step * (j % q)) b q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
    rw [crt_periodic_filter_card_prod Q (fun q hq => (hQ q hq).1)
      (fun q j => ¬ (q ∣ (step * j + b))) hper]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop, _⟩ := hQ q hq
    have hgap1 : ¬ (q ∣ ((b + 1) - b)) := by rw [Nat.add_sub_cancel_left]; exact hq_pr.not_dvd_one
    exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b 1) hgap1).2.1
  have hSfM : periodicTotal P fM = Phi := hSf_single b₁
  have hSfP : periodicTotal P fP = Phi := hSf_single b₂
  have h01M : ∀ j < P, fM j = 0 ∨ fM j = 1 := fun j _ => by
    unfold fM harmonicSingleOpenInd; split_ifs <;> simp
  have h01P : ∀ j < P, fP j = 0 ∨ fP j = 1 := fun j _ => by
    unfold fP harmonicSingleOpenInd; split_ifs <;> simp
  have h01Tw : ∀ j < P, fTw j = 0 ∨ fTw j = 1 := fun j _ => by
    unfold fTw harmonicBothOpenInd; split_ifs <;> simp
  have hbaseM := sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos fM h01M
  have hbaseP := sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos fP h01P
  have hbaseTw := sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos fTw h01Tw
  have hvar_eq : windowClippingVarianceInt P L fM = windowClippingVarianceInt P L fP := by
    rw [hbaseM.2.2.1, hbaseP.2.2.1, hSfM, hSfP]
    congr 2
    have hM2_eq : (∑ a ∈ Finset.range P, slidingWindowCount P L fM a ^ 2) =
        ∑ a ∈ Finset.range P, slidingWindowCount P L fP a ^ 2 := by
      rw [hbaseM.2.2.2, hbaseP.2.2.2, hSfM, hSfP]
      congr 2
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      rw [closed_form_crt_single_rail_autocorrelation Q (b := b₁) d hQ3,
        closed_form_crt_single_rail_autocorrelation Q (b := b₂) d hQ3]
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fM a ^ 2 : ℕ) : ℤ) =
        ((∑ a ∈ Finset.range P, slidingWindowCount P L fP a ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hM2_eq
    rw [Nat.cast_sum, Nat.cast_sum] at hz
    simpa only [Nat.cast_pow] using hz
  have hSfTw : periodicTotal P fTw = Tw :=
    (closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ).1
  have hsumM_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L fM a : ℤ)) = (L : ℤ) * (Phi : ℤ) := by
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fM a : ℕ) : ℤ) = ((L * Phi : ℕ) : ℤ) := by
      exact_mod_cast (hSfM ▸ hbaseM.1)
    rw [Nat.cast_sum, Nat.cast_mul] at hz; exact hz
  have hsumP_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L fP a : ℤ)) = (L : ℤ) * (Phi : ℤ) := by
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fP a : ℕ) : ℤ) = ((L * Phi : ℕ) : ℤ) := by
      exact_mod_cast (hSfP ▸ hbaseP.1)
    rw [Nat.cast_sum, Nat.cast_mul] at hz; exact hz
  have hsumTw_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L fTw a : ℤ)) = (L : ℤ) * (Tw : ℤ) := by
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fTw a : ℕ) : ℤ) = ((L * Tw : ℕ) : ℤ) := by
      exact_mod_cast (hSfTw ▸ hbaseTw.1)
    rw [Nat.cast_sum, Nat.cast_mul] at hz; exact hz
  have hcov_exp : crossRailWindowCovInt P L fM fP =
      (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P,
        (slidingWindowCount P L fM a : ℤ) * (slidingWindowCount P L fP a : ℤ)) -
      (P : ℤ) * ((L : ℤ) * (Phi : ℤ)) ^ 2 := by
    unfold crossRailWindowCovInt
    rw [hSfM, hSfP]
    have hpt : ∀ a ∈ Finset.range P,
        ((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (Phi : ℤ)) *
        ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (Phi : ℤ)) =
        (P : ℤ) ^ 2 * ((slidingWindowCount P L fM a : ℤ) * (slidingWindowCount P L fP a : ℤ)) -
        (P : ℤ) * (L : ℤ) * (Phi : ℤ) * (slidingWindowCount P L fM a : ℤ) -
        (P : ℤ) * (L : ℤ) * (Phi : ℤ) * (slidingWindowCount P L fP a : ℤ) +
        ((L : ℤ) * (Phi : ℤ)) ^ 2 := fun a _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsumM_z, hsumP_z]
    ring
  have hbridge : (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) =
      (P : ℤ) * (L : ℤ) ^ 2 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2) -
        crossRailWindowCovInt P L fM fP := by
    unfold windowBilateralCovInt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumTw_z, hcov_exp]
    ring
  have hamgm_up : crossRailWindowCovInt P L fM fP ≤ windowClippingVarianceInt P L fM := by
    have h2 : 2 * crossRailWindowCovInt P L fM fP ≤
        windowClippingVarianceInt P L fM + windowClippingVarianceInt P L fP := by
      unfold crossRailWindowCovInt windowClippingVarianceInt
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have hsq : (0 : ℤ) ≤
          (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) -
           ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))) ^ 2 :=
        sq_nonneg _
      linarith
    linarith
  have hamgm_lo : -windowClippingVarianceInt P L fM ≤ crossRailWindowCovInt P L fM fP := by
    have h2 : -(windowClippingVarianceInt P L fM + windowClippingVarianceInt P L fP) ≤
        2 * crossRailWindowCovInt P L fM fP := by
      unfold crossRailWindowCovInt windowClippingVarianceInt
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hsum_nn : (0 : ℤ) ≤ ∑ a ∈ Finset.range P,
          (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) +
           ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))) ^ 2 :=
        Finset.sum_nonneg fun a _ => sq_nonneg _
      have hexp : (∑ a ∈ Finset.range P,
          (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) +
           ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))) ^ 2) =
          (∑ a ∈ Finset.range P,
            (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) ^ 2 +
             ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ)) ^ 2)) +
          ∑ a ∈ Finset.range P,
            2 * (((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) *
                 ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      linarith
    linarith
  have h34_nat : 3 * Phi ^ 2 < 4 * (P * Tw) :=
    (prime_tail_anti_synchronization_product_floor Q (by norm_num : 5 ≤ 5)
      (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩)).2.2.2.2
  have h34_z : 3 * (Phi : ℤ) ^ 2 < 4 * ((P : ℤ) * (Tw : ℤ)) := by
    have hz : ((3 * Phi ^ 2 : ℕ) : ℤ) < ((4 * (P * Tw) : ℕ) : ℤ) := by exact_mod_cast h34_nat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at hz
    exact hz
  have hfloor_le : -(P : ℤ) * (L : ℤ) ^ 2 * (Phi : ℤ) ^ 2 - 4 * windowClippingVarianceInt P L fM ≤
      4 * (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) := by
    have hPL2_nn : (0 : ℤ) ≤ (P : ℤ) * (L : ℤ) ^ 2 := by positivity
    have hterm : -(Phi : ℤ) ^ 2 ≤ 4 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2) := by linarith
    have hmul : (P : ℤ) * (L : ℤ) ^ 2 * (-(Phi : ℤ) ^ 2) ≤
        (P : ℤ) * (L : ℤ) ^ 2 * (4 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hterm hPL2_nn
    linarith
  refine ⟨hvar_eq, hbridge, hamgm_lo, hamgm_up, hfloor_le, fun hLpos => ?_⟩
  have hPL2_pos : (0 : ℤ) < (P : ℤ) * (L : ℤ) ^ 2 := by
    have h1 : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP_pos
    have h2 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLpos
    positivity
  have hterm : -(Phi : ℤ) ^ 2 < 4 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2) := by linarith
  have hmul : (P : ℤ) * (L : ℤ) ^ 2 * (-(Phi : ℤ) ^ 2) <
      (P : ℤ) * (L : ℤ) ^ 2 * (4 * ((P : ℤ) * (Tw : ℤ) - (Phi : ℤ) ^ 2)) :=
    mul_lt_mul_of_pos_left hterm hPL2_pos
  linarith

/-- **`R8.6`:** Single-Rail Bisected Sub-Poisson Convex Inheritance Theorem:
    For ANY disjoint split `Q = Q₁ ∪ Q₂` where `Q₂` satisfies ONLY `∀ q ∈ Q₂, L ≤ q`:
    1. `Var_single(L; Q₁ ∪ Q₂) ≤ P₂ · φ₂² · Var_single(L; Q₁) + P₁² · P₂ · L · φ₁ · φ₂ · (P₂ - φ₂)`;
    2. **Sub-Poisson Preservation:** `Var_single(L; Q₁) ≤ P₁² · L · φ₁ ⇒ Var_single(L; Q₁ ∪ Q₂) ≤ P² · L · φ`! -/
theorem single_rail_bisected_sub_poisson_convex_inheritance
    (Q₁ Q₂ : Finset ℕ) {step b L : ℕ} (hdisj : Disjoint Q₁ Q₂)
    (hQ1 : ∀ q ∈ Q₁, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q)
    (hQ2 : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ L ≤ q) :
    let P₁ := ∏ q ∈ Q₁, q
    let Phi₁ := ∏ q ∈ Q₁, (q - 1)
    let P₂ := ∏ q ∈ Q₂, q
    let Phi₂ := ∏ q ∈ Q₂, (q - 1)
    let Q := Q₁ ∪ Q₂
    let P := ∏ q ∈ Q, q
    let Phi := ∏ q ∈ Q, (q - 1)
    let f1 := harmonicSingleOpenInd Q₁ step b
    let f12 := harmonicSingleOpenInd Q step b
    windowClippingVarianceInt P L f12 ≤
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Phi₁ : ℤ) * (Phi₂ : ℤ) * ((P₂ : ℤ) - (Phi₂ : ℤ)) ∧
    (windowClippingVarianceInt P₁ L f1 ≤ (P₁ : ℤ) ^ 2 * (L : ℤ) * (Phi₁ : ℤ) →
      windowClippingVarianceInt P L f12 ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Phi : ℤ)) := by
  dsimp only
  set P₁ := ∏ q ∈ Q₁, q
  set Phi₁ := ∏ q ∈ Q₁, (q - 1)
  set P₂ := ∏ q ∈ Q₂, q
  set Phi₂ := ∏ q ∈ Q₂, (q - 1)
  set Tw₂ := ∏ q ∈ Q₂, (q - 2)
  set Q := Q₁ ∪ Q₂
  set P := ∏ q ∈ Q, q
  set Phi := ∏ q ∈ Q, (q - 1)
  set f1 := harmonicSingleOpenInd Q₁ step b
  set f12 := harmonicSingleOpenInd Q step b
  have hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact hQ1 q h1
    · exact ⟨(hQ2 q h2).1, (hQ2 q h2).2.1, (hQ2 q h2).2.2.1⟩
  have hP₁_pos : 0 < P₁ := Finset.prod_pos fun q hq => (hQ1 q hq).1.pos
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hP_mul : P = P₁ * P₂ := Finset.prod_union hdisj
  have hPhi_mul : Phi = Phi₁ * Phi₂ := Finset.prod_union hdisj
  have hSf_gen : ∀ (R : Finset ℕ), (∀ q ∈ R, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q) →
      periodicTotal (∏ q ∈ R, q) (harmonicSingleOpenInd R step b) = ∏ q ∈ R, (q - 1) := by
    intro R hR
    have hcf : periodicTotal (∏ q ∈ R, q) (harmonicSingleOpenInd R step b) =
        ((Finset.range (∏ q ∈ R, q)).filter (fun j => ∀ q ∈ R, ¬ (q ∣ (step * j + b)))).card := by
      unfold periodicTotal harmonicSingleOpenInd; rw [Finset.card_filter]
    rw [hcf]
    have hper : ∀ q ∈ R, ∀ j : ℕ, (¬ (q ∣ (step * j + b))) ↔ (¬ (q ∣ (step * (j % q) + b))) := by
      intro q _ j; refine not_congr ?_
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * j) b q, Nat.mul_mod step j q,
        Nat.add_mod (step * (j % q)) b q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
    rw [crt_periodic_filter_card_prod R (fun q hq => (hR q hq).1)
      (fun q j => ¬ (q ∣ (step * j + b))) hper]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop⟩ := hR q hq
    have hgap1 : ¬ (q ∣ ((b + 1) - b)) := by rw [Nat.add_sub_cancel_left]; exact hq_pr.not_dvd_one
    exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b 1) hgap1).2.1
  have h01_1 : ∀ j < P₁, f1 j = 0 ∨ f1 j = 1 := fun j _ => by
    unfold f1 harmonicSingleOpenInd; split_ifs <;> simp
  have h01_12 : ∀ j < P, f12 j = 0 ∨ f12 j = 1 := fun j _ => by
    unfold f12 harmonicSingleOpenInd; split_ifs <;> simp
  have hb1 := sliding_window_mean_variance_and_autocorr_identity (L := L) hP₁_pos f1 h01_1
  have hb12 := sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos f12 h01_12
  set S1 := ∑ d ∈ Finset.Ico 1 L, (L - d) * ∏ q ∈ Q₁, (q - if q ∣ d then 1 else 2)
  set S12 := ∑ d ∈ Finset.Ico 1 L, (L - d) * ∏ q ∈ Q, (q - if q ∣ d then 1 else 2)
  have hS12_eq : S12 = S1 * Tw₂ := by
    dsimp only [S12, S1, Tw₂]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.prod_union hdisj, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
    have hnd : ¬ (q ∣ d) := fun h => by linarith [Nat.le_of_dvd (by linarith) h, (hQ2 q hq).2.2.2]
    simp only [eq_false hnd, ↓reduceIte]
  have hPTw_le : P₂ * Tw₂ ≤ Phi₂ ^ 2 := by
    dsimp only [P₂, Tw₂, Phi₂]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun q hq =>
      le_of_lt (crt_autocorr_generic_anti_bunching_and_resonance_laws (hQ2 q hq).2.1).2.2.2.2
  have hPTw_z : (P₂ : ℤ) * (Tw₂ : ℤ) ≤ (Phi₂ : ℤ) ^ 2 := by
    have hz : ((P₂ * Tw₂ : ℕ) : ℤ) ≤ ((Phi₂ ^ 2 : ℕ) : ℤ) := by exact_mod_cast hPTw_le
    rw [Nat.cast_mul, Nat.cast_pow] at hz; exact hz
  have hvar1 : windowClippingVarianceInt P₁ L f1 =
      (P₁ : ℤ) ^ 2 * ((L : ℤ) * (Phi₁ : ℤ) + 2 * (S1 : ℤ)) - (P₁ : ℤ) * ((L : ℤ) * (Phi₁ : ℤ)) ^ 2 := by
    have hM2 := hb1.2.2.2
    rw [hSf_gen Q₁ hQ1] at hM2
    have hsum_eq : (∑ d ∈ Finset.Ico 1 L, (L - d) * periodicAutocorr P₁ f1 d) = S1 :=
      Finset.sum_congr rfl fun d _ => by
        rw [closed_form_crt_single_rail_autocorrelation Q₁ d hQ1]
    rw [hsum_eq] at hM2
    rw [hb1.2.2.1, hSf_gen Q₁ hQ1]
    have hM2_z : (∑ a ∈ Finset.range P₁, (slidingWindowCount P₁ L f1 a : ℤ) ^ 2) =
        (L : ℤ) * (Phi₁ : ℤ) + 2 * (S1 : ℤ) := by
      have hz : ((∑ a ∈ Finset.range P₁, slidingWindowCount P₁ L f1 a ^ 2 : ℕ) : ℤ) =
          ((L * Phi₁ + 2 * S1 : ℕ) : ℤ) := by exact_mod_cast hM2
      rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hz
      simpa only [Nat.cast_pow] using hz
    rw [hM2_z]
  have hvar12 : windowClippingVarianceInt P L f12 =
      (P : ℤ) ^ 2 * ((L : ℤ) * (Phi : ℤ) + 2 * ((S1 : ℤ) * (Tw₂ : ℤ))) -
      (P : ℤ) * ((L : ℤ) * (Phi : ℤ)) ^ 2 := by
    have hM2 := hb12.2.2.2
    rw [hSf_gen Q hQ] at hM2
    have hsum_eq : (∑ d ∈ Finset.Ico 1 L, (L - d) * periodicAutocorr P f12 d) = S12 :=
      Finset.sum_congr rfl fun d _ => by
        rw [closed_form_crt_single_rail_autocorrelation Q d hQ]
    rw [hsum_eq, hS12_eq] at hM2
    rw [hb12.2.2.1, hSf_gen Q hQ]
    have hM2_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L f12 a : ℤ) ^ 2) =
        (L : ℤ) * (Phi : ℤ) + 2 * ((S1 : ℤ) * (Tw₂ : ℤ)) := by
      have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L f12 a ^ 2 : ℕ) : ℤ) =
          ((L * Phi + 2 * (S1 * Tw₂) : ℕ) : ℤ) := by exact_mod_cast hM2
      rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hz
      simpa only [Nat.cast_pow] using hz
    rw [hM2_z]
  have hPz : (P : ℤ) = (P₁ : ℤ) * (P₂ : ℤ) := by exact_mod_cast hP_mul
  have hPhiz : (Phi : ℤ) = (Phi₁ : ℤ) * (Phi₂ : ℤ) := by exact_mod_cast hPhi_mul
  have hdiff_id :
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Phi₁ : ℤ) * (Phi₂ : ℤ) * ((P₂ : ℤ) - (Phi₂ : ℤ)) -
      windowClippingVarianceInt P L f12 =
      2 * (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (S1 : ℤ) * ((Phi₂ : ℤ) ^ 2 - (P₂ : ℤ) * (Tw₂ : ℤ)) := by
    rw [hvar1, hvar12, hPz, hPhiz]; ring
  have hmain : windowClippingVarianceInt P L f12 ≤
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Phi₁ : ℤ) * (Phi₂ : ℤ) * ((P₂ : ℤ) - (Phi₂ : ℤ)) := by
    have hnn : (0 : ℤ) ≤ 2 * (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (S1 : ℤ) * ((Phi₂ : ℤ) ^ 2 - (P₂ : ℤ) * (Tw₂ : ℤ)) := by
      have h1 : (0 : ℤ) ≤ (Phi₂ : ℤ) ^ 2 - (P₂ : ℤ) * (Tw₂ : ℤ) := by linarith
      positivity
    linarith
  refine ⟨hmain, fun hsub1 => ?_⟩
  have hmul_le : (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 ≤
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (Phi₁ : ℤ)) :=
    mul_le_mul_of_nonneg_left hsub1 (by positivity)
  have hsum_eq :
      (P₂ : ℤ) * (Phi₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (Phi₁ : ℤ)) +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Phi₁ : ℤ) * (Phi₂ : ℤ) * ((P₂ : ℤ) - (Phi₂ : ℤ)) =
      (P : ℤ) ^ 2 * (L : ℤ) * (Phi : ℤ) := by
    rw [hPz, hPhiz]; ring
  linarith

-- ============================================================================
-- SECTION 4: EXACT ONE-PRIME FANO RECURRENCE & SINGLE-PRIME SUB-POISSON LAW
-- ============================================================================

/-- Prime-local one-step variance kernel `w_q(d) = q * (q - ν(q; d)) - (q - 2)^2`
    (`-4` on non-resonant lags, `+(q - 4)` on cross-resonant lags, `+2(q - 2)` on `q ∣ d`). -/
def onePrimeStepKernel (step g q d : ℕ) : ℤ :=
  (q : ℤ) * ((q - twinAutocorrForbiddenCount step g q d : ℕ) : ℤ) - ((q - 2 : ℕ) : ℤ) ^ 2

/-- **`R8.7`:** Exact Pure-`ℤ` One-Prime Variance Recurrence & Zero-Mean Step Kernel
    (generalizes `R7.6` to ARBITRARY RESONANT OR NON-RESONANT primes `q ∉ Q`!):
    1. **Exact Zero-Mean Kernel:** `∑_{d < q} w_q(d) = 0`;
    2. **Exact One-Prime Recurrence:**
       `Var(L; insert q Q) = q*(q-2)^2 * Var(L; Q) + 2*P^2*q*L*Tw*(q-2) + 2*P^2*q * ∑_{1≤d<L} (L - d) * C_Q(d) * w_q(d)`;
    3. **Resonant Sub-Poisson Induction Step:** whenever `Var(L; Q) ≤ P^2 * L * Tw` AND
       `∑_{1≤d<L} (L - d) * C_Q(d) * w_q(d) ≤ 0`, we get `Var(L; insert q Q) ≤ P'^2 * L * Tw'`! -/
theorem one_prime_variance_step_recurrence_and_zero_mean_kernel
    (Q : Finset ℕ) {q step b₁ b₂ L : ℕ} (hqnQ : q ∉ Q) (hb : b₁ ≤ b₂)
    (hQ : ∀ r ∈ Q, Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)))
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ r ∈ Q, r
    let Tw := ∏ r ∈ Q, (r - 2)
    let Q' := insert q Q
    let P' := ∏ r ∈ Q', r
    let Tw' := ∏ r ∈ Q', (r - 2)
    let f := harmonicBothOpenInd Q step b₁ b₂
    let f' := harmonicBothOpenInd Q' step b₁ b₂
    let Δ_step : ℤ := ∑ d ∈ Finset.Ico 1 L,
      ((L - d : ℕ) : ℤ) *
        ((∏ r ∈ Q, (r - twinAutocorrForbiddenCount step (b₂ - b₁) r d) : ℕ) : ℤ) *
        onePrimeStepKernel step (b₂ - b₁) q d
    (∑ d ∈ Finset.range q, onePrimeStepKernel step (b₂ - b₁) q d) = 0 ∧
    windowClippingVarianceInt P' L f' =
      (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * windowClippingVarianceInt P L f +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * (L : ℤ) * (Tw : ℤ) * ((q - 2 : ℕ) : ℤ) +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * Δ_step ∧
    (windowClippingVarianceInt P L f ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) →
      Δ_step ≤ 0 →
      windowClippingVarianceInt P' L f' ≤ (P' : ℤ) ^ 2 * (L : ℤ) * (Tw' : ℤ)) := by
  dsimp only
  set P := ∏ r ∈ Q, r
  set Tw := ∏ r ∈ Q, (r - 2)
  set Q' := insert q Q
  set P' := ∏ r ∈ Q', r
  set Tw' := ∏ r ∈ Q', (r - 2)
  set f := harmonicBothOpenInd Q step b₁ b₂
  set f' := harmonicBothOpenInd Q' step b₁ b₂
  set g := b₂ - b₁
  set Δ_step : ℤ := ∑ d ∈ Finset.Ico 1 L,
    ((L - d : ℕ) : ℤ) *
      ((∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d) : ℕ) : ℤ) *
      onePrimeStepKernel step g q d
  have hQ' : ∀ r ∈ Q', Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ g) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrQ
    · exact hq
    · exact hQ r hrQ
  -- 1. Zero mean of w_q(d) over range q via γ_q(d) = q * w_q(d) and zero mean of c_q!
  have hzero_w : (∑ d ∈ Finset.range q, onePrimeStepKernel step g q d) = 0 := by
    have hmul : (q : ℤ) * (∑ d ∈ Finset.range q, onePrimeStepKernel step g q d) = 0 := by
      rw [Finset.mul_sum]
      have hrew : (∑ d ∈ Finset.range q, (q : ℤ) * onePrimeStepKernel step g q d) =
          ∑ d ∈ Finset.range q, centeredWaveAutocorr step b₁ b₂ q d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold onePrimeStepKernel
        exact (centeredWaveAutocorr_exact_values (d := d) hb hq.1 hq.2.1 hq.2.2.1 hq.2.2.2).1.symm
      rw [hrew]
      unfold centeredWaveAutocorr
      rw [Finset.sum_comm]
      have hinner : ∀ r ∈ Finset.range q,
          (∑ d ∈ Finset.range q, centeredPairWave step b₁ b₂ q r *
            centeredPairWave step b₁ b₂ q ((r + d) % q)) = 0 := by
        intro r _
        rw [← Finset.mul_sum]
        have hcomm : (∑ d ∈ Finset.range q, centeredPairWave step b₁ b₂ q ((r + d) % q)) =
            ∑ d ∈ Finset.range q, centeredPairWave step b₁ b₂ q ((d + r) % q) :=
          Finset.sum_congr rfl fun d _ => by rw [Nat.add_comm]
        rw [hcomm, sum_range_cyclic_shift_int hq.1.pos r (centeredPairWave step b₁ b₂ q)]
        have hQ1 : ∀ p ∈ ({q} : Finset ℕ), Nat.Prime p ∧ 5 ≤ p ∧ Nat.Coprime step p ∧ ¬ (p ∣ g) := by
          intro p hp; rw [Finset.mem_singleton.mp hp]; exact hq
        rw [(centeredPairWave_zero_mean_and_window_powerset_expansion {q} (L := 1) hb hQ1).2.1 q
          (Finset.mem_singleton_self q), mul_zero]
      exact Finset.sum_eq_zero hinner
    have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.1.ne_zero
    exact (mul_eq_zero.mp hmul).resolve_left hq_ne
  -- 2. Exact one-prime variance recurrence
  have hP'_eq : P' = q * P := Finset.prod_insert hqnQ
  have hTw'_eq : Tw' = (q - 2) * Tw := Finset.prod_insert hqnQ
  have hP'_z : (P' : ℤ) = (q : ℤ) * (P : ℤ) := by exact_mod_cast hP'_eq
  have hTw'_z : (Tw' : ℤ) = ((q - 2 : ℕ) : ℤ) * (Tw : ℤ) := by exact_mod_cast hTw'_eq
  have hcrit := closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ
  have hcrit' := closed_form_harmonic_window_survival_and_zero_desert_criterion Q' (L := L) hb hQ'
  set SQ := ∑ d ∈ Finset.Ico 1 L, (L - d) * ∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d)
  set SQ' := ∑ d ∈ Finset.Ico 1 L, (L - d) * ∏ r ∈ Q', (r - twinAutocorrForbiddenCount step g r d)
  have hvarQ : windowClippingVarianceInt P L f =
      (P : ℤ) ^ 2 * ((L : ℤ) * (Tw : ℤ) + 2 * (SQ : ℤ)) - (P : ℤ) * ((L : ℤ) * (Tw : ℤ)) ^ 2 := by
    rw [hcrit.2.2.1]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rfl
  have hvarQ' : windowClippingVarianceInt P' L f' =
      (P' : ℤ) ^ 2 * ((L : ℤ) * (Tw' : ℤ) + 2 * (SQ' : ℤ)) - (P' : ℤ) * ((L : ℤ) * (Tw' : ℤ)) ^ 2 := by
    rw [hcrit'.2.2.1]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rfl
  have hS_rel : (q : ℤ) * (SQ' : ℤ) - ((q - 2 : ℕ) : ℤ) ^ 2 * (SQ : ℤ) = Δ_step := by
    have hSQ_z : (SQ : ℤ) = ∑ d ∈ Finset.Ico 1 L,
        ((L - d : ℕ) : ℤ) * ((∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d) : ℕ) : ℤ) := by
      dsimp only [SQ]; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun d _ => Nat.cast_mul _ _
    have hSQ'_z : (SQ' : ℤ) = ∑ d ∈ Finset.Ico 1 L,
        ((L - d : ℕ) : ℤ) *
        (((q - twinAutocorrForbiddenCount step g q d : ℕ) : ℤ) *
         ((∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d) : ℕ) : ℤ)) := by
      dsimp only [SQ']; rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Nat.cast_mul, Finset.prod_insert hqnQ, Nat.cast_mul]
    rw [hSQ_z, hSQ'_z, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    dsimp only [Δ_step]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold onePrimeStepKernel; ring
  have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith [hq.2.1])
  have hrec : windowClippingVarianceInt P' L f' =
      (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * windowClippingVarianceInt P L f +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * (L : ℤ) * (Tw : ℤ) * ((q - 2 : ℕ) : ℤ) +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * Δ_step := by
    rw [hvarQ, hvarQ', hP'_z, hTw'_z, ← hS_rel, hq2_z]; ring
  refine ⟨hzero_w, hrec, fun hsub hΔ => ?_⟩
  have hmul : (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * windowClippingVarianceInt P L f ≤
      (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * ((P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ)) :=
    mul_le_mul_of_nonneg_left hsub (by positivity)
  have hΔ_term : 2 * (P : ℤ) ^ 2 * (q : ℤ) * Δ_step ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hΔ
  have htarget :
      (q : ℤ) * ((q - 2 : ℕ) : ℤ) ^ 2 * ((P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ)) +
      2 * (P : ℤ) ^ 2 * (q : ℤ) * (L : ℤ) * (Tw : ℤ) * ((q - 2 : ℕ) : ℤ) =
      (P' : ℤ) ^ 2 * (L : ℤ) * (Tw' : ℤ) := by
    rw [hP'_z, hTw'_z, hq2_z]; ring
  linarith

/-- **`R8.8`:** Unconditional Strict Sub-Poisson Law for EVERY Single Prime `q ≥ 5` and EVERY `L ≥ 1`:
    `Var(L; {q}) < q^2 * L * (q - 2)` (`Fano(L; {q}) < 1`, even for adjacent hit pairs)! -/
theorem single_prime_strict_sub_poisson_all_lengths
    {q step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂) (hL : 0 < L)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) <
      (q : ℤ) ^ 2 * (L : ℤ) * ((q - 2 : ℕ) : ℤ) := by
  have hQ1 : ∀ r ∈ ({q} : Finset ℕ), Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)) := by
    intro r hr; rw [Finset.mem_singleton.mp hr]; exact hq
  have hparseval := (exact_pure_int_parseval_window_variance_decomposition {q} (L := L) hb hQ1).1
  have hpow : ({q} : Finset ℕ).powerset.erase ∅ = {{q}} := by
    ext D; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_singleton,
      Finset.subset_singleton_iff]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact False.elim (hne rfl)
      · rfl
    · rintro rfl
      exact ⟨Finset.singleton_ne_empty q, Or.inr rfl⟩
  have hP1 : (∏ r ∈ ({q} : Finset ℕ), r) = q := Finset.prod_singleton _ _
  rw [hP1, hpow, Finset.sum_singleton] at hparseval
  have hw1 : modeComplementWeight {q} {q} = 1 := by
    unfold modeComplementWeight; rw [Finset.sdiff_self, Finset.prod_empty]
  rw [hw1, one_pow, one_mul] at hparseval
  have hub := (single_prime_parseval_mode_energy_universal_bound {q} (L := L) hb hQ1).1 q
    (Finset.mem_singleton_self q)
  dsimp only at hub
  rw [hP1, Finset.sdiff_self, Finset.prod_empty, one_mul] at hub
  have hvar_le_4 : windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) ≤
      4 * (q : ℤ) * ((L % q : ℕ) : ℤ) * ((q : ℤ) - ((L % q : ℕ) : ℤ)) := by
    rw [hparseval, hub.1]; exact hub.2.1
  have hvar_le_q3 : windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) ≤ (q : ℤ) ^ 3 :=
    le_trans hvar_le_4 hub.2.2
  have hq5_z : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.2.1
  have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith [hq.2.1])
  rcases le_or_gt q L with hqL | hLq
  · have hqL_z : (q : ℤ) ≤ (L : ℤ) := by exact_mod_cast hqL
    have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
    have h1 : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 2 * (L : ℤ) := by nlinarith
    have h2 : (q : ℤ) ^ 2 * (L : ℤ) < (q : ℤ) ^ 2 * (L : ℤ) * ((q : ℤ) - 2) := by
      have hq2L_pos : (0 : ℤ) < (q : ℤ) ^ 2 * (L : ℤ) := by nlinarith
      nlinarith
    rw [hq2_z]; linarith
  · have hmod : L % q = L := Nat.mod_eq_of_lt hLq
    rw [hmod] at hvar_le_4
    have hL_pos_z : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    have hLq_z : (L : ℤ) < (q : ℤ) := by exact_mod_cast hLq
    by_cases hq7 : 7 ≤ q
    · have hq7_z : (7 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq7
      have h1 : 4 * (q : ℤ) * (L : ℤ) * ((q : ℤ) - (L : ℤ)) < 4 * (q : ℤ) ^ 2 * (L : ℤ) := by
        have hqL_pos : (0 : ℤ) < (q : ℤ) * (L : ℤ) := by nlinarith
        nlinarith
      have h2 : 4 * (q : ℤ) ^ 2 * (L : ℤ) < (q : ℤ) ^ 2 * (L : ℤ) * ((q : ℤ) - 2) := by
        have hq2L_pos : (0 : ℤ) < (q : ℤ) ^ 2 * (L : ℤ) := by positivity
        nlinarith
      rw [hq2_z]; linarith
    · -- Since q is prime and 5 ≤ q < 7, q = 5!
      have hq_eq5 : q = 5 := by
        have hlt7 : q < 7 := Nat.lt_of_not_ge hq7
        have hne6 : q ≠ 6 := by
          intro h6; subst h6
          have h2 : 2 ∣ 6 := by norm_num
          rcases hq.1.eq_one_or_self_of_dvd 2 h2 with h | h <;> norm_num at h
        have h56 : q = 5 ∨ q = 6 := by
          rcases eq_or_lt_of_le hq.2.1 with h5 | hgt5
          · exact Or.inl h5.symm
          · exact Or.inr (by linarith)
        exact h56.resolve_right hne6
      subst hq_eq5
      by_cases hL1 : L = 1
      · subst hL1
        have hcrit := (closed_form_harmonic_window_survival_and_zero_desert_criterion {5} (L := 1) hb hQ1).2.2.1
        simp only [Finset.prod_singleton, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] at hcrit
        rw [hcrit]; norm_num
      · have hL2 : (2 : ℤ) ≤ (L : ℤ) := by
          have : 2 ≤ L := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hL) with h | h
            · exact False.elim (hL1 h.symm)
            · exact h
          exact_mod_cast this
        rw [hq2_z]; norm_num at *; nlinarith


end


end ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovAndOnePrimeStep
