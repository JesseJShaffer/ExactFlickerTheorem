module

public import TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovPrelims

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3ModeEnergyAndCRTAutocorr

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- Cross-rail forward autocorrelation `C^+_{M,P}(d) = ∑_{a < P} f_M(a) * f_P((a + d) % P)`. -/
def crossRailAutocorrPlus (P : ℕ) (fM fP : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ a ∈ Finset.range P, fM a * fP ((a + d) % P)

/-- Cross-rail backward autocorrelation `C^-_{M,P}(d) = ∑_{a < P} f_M((a + d) % P) * f_P(a)`. -/
def crossRailAutocorrMinus (P : ℕ) (fM fP : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ a ∈ Finset.range P, fM ((a + d) % P) * fP a

/-- Window-clipped bilateral covariance `Δ_corr(a) = L * N_Tw(a) - N_M(a) * N_P(a)`
    (pointwise equal to `L * Jb(a) - Tm(a) * Tp(a)`). -/
def windowBilateralCovInt (P L : ℕ) (fM fP fTw : ℕ → ℕ) (a : ℕ) : ℤ :=
  (L : ℤ) * (slidingWindowCount P L fTw a : ℤ) -
    (slidingWindowCount P L fM a : ℤ) * (slidingWindowCount P L fP a : ℤ)

/-- Scaled period covariance `Cov_a(N_M, N_P) = ∑_{a < P} (P * N_M(a) - L * S_M) * (P * N_P(a) - L * S_P)`. -/
def crossRailWindowCovInt (P L : ℕ) (fM fP : ℕ → ℕ) : ℤ :=
  ∑ a ∈ Finset.range P,
    ((P : ℤ) * (slidingWindowCount P L fM a : ℤ) - (L : ℤ) * (periodicTotal P fM : ℤ)) *
    ((P : ℤ) * (slidingWindowCount P L fP a : ℤ) - (L : ℤ) * (periodicTotal P fP : ℤ))


-- ============================================================================
-- SECTION 2: CLOSED-FORM CROSS-RAIL AUTOCORRELATIONS & BILATERAL COVARIANCE
-- ============================================================================

/-- **`R8.3`:** Exact Closed-Form CRT Cross-Rail Autocorrelations `C^+_{M,P}(d)` & `C^-_{M,P}(d)`:
    1. `C^+_{M,P}(d) = ∏_{q ∈ Q} (q - if q ∣ (step * d + g) then 1 else 2) ≥ Tw`;
    2. `C^-_{M,P}(d) = ∏_{q ∈ Q} (q - if (q : ℤ) ∣ (step * d - g) then 1 else 2) ≥ Tw`;
    3. On single-hit lags (`step * L + g < q` & `step * d ≠ g`), BOTH equal `Tw` EXACTLY! -/
theorem closed_form_crt_cross_rail_autocorrelations
    (Q : Finset ℕ) {step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (d : ℕ)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let g := b₂ - b₁
    let fM := harmonicSingleOpenInd Q step b₁
    let fP := harmonicSingleOpenInd Q step b₂
    crossRailAutocorrPlus P fM fP d =
      ∏ q ∈ Q, (q - if q ∣ (step * d + g) then 1 else 2) ∧
    crossRailAutocorrMinus P fM fP d =
      ∏ q ∈ Q, (q - if (q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ)) then 1 else 2) ∧
    Tw ≤ crossRailAutocorrPlus P fM fP d ∧
    Tw ≤ crossRailAutocorrMinus P fM fP d := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set g := b₂ - b₁
  set fM := harmonicSingleOpenInd Q step b₁
  set fP := harmonicSingleOpenInd Q step b₂
  have hQ_pr : ∀ q ∈ Q, Nat.Prime q := fun q hq => (hQ q hq).1
  have hper_dvd : ∀ (c q j : ℕ), (q ∣ (step * j + c)) ↔ (q ∣ (step * (j % q) + c)) := by
    intro c q j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod (step * j) c q, Nat.mul_mod step j q,
      Nat.add_mod (step * (j % q)) c q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
  -- Forward cross-rail C^+(d)
  have hplus : crossRailAutocorrPlus P fM fP d =
      ∏ q ∈ Q, (q - if q ∣ (step * d + g) then 1 else 2) := by
    have hcard : crossRailAutocorrPlus P fM fP d =
        ((Finset.range P).filter (fun j =>
          ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))).card := by
      unfold crossRailAutocorrPlus fM fP harmonicSingleOpenInd
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hshift : ∀ q ∈ Q, (q ∣ (step * ((j + d) % P) + b₂)) ↔ (q ∣ (step * j + (step * d + b₂))) := by
        intro q hq
        have hqP : q ∣ P := Finset.dvd_prod_of_mem id hq
        rw [hper_dvd b₂ q ((j + d) % P), Nat.mod_mod_of_dvd (j + d) hqP, ← hper_dvd b₂ q (j + d)]
        have : step * (j + d) + b₂ = step * j + (step * d + b₂) := by ring
        rw [this]
      have hiff : ((∀ q ∈ Q, ¬ (q ∣ (step * j + b₁))) ∧
          (∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₂)))) ↔
          (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) := by
        constructor
        · rintro ⟨h1, h2⟩ q hq; exact ⟨h1 q hq, fun hd => h2 q hq ((hshift q hq).mpr hd)⟩
        · intro ha; exact ⟨fun q hq => (ha q hq).1, fun q hq hd => (ha q hq).2 ((hshift q hq).mp hd)⟩
      by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁))
      · by_cases h2 : ∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₂))
        · have h3 := hiff.mp ⟨h1, h2⟩
          simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte, mul_one]
        · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) :=
            fun ha => h2 (hiff.mpr ha).2
          simp only [eq_false h2, eq_false h3, ↓reduceIte, mul_zero]
      · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) :=
          fun ha => h1 (hiff.mpr ha).1
        simp only [eq_false h1, eq_false h3, ↓reduceIte, zero_mul]
    rw [hcard, crt_periodic_filter_card_prod Q hQ_pr
      (fun q j => ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))
      (fun q _ j => and_congr (not_congr (hper_dvd b₁ q j)) (not_congr (hper_dvd (step * d + b₂) q j)))]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop, _⟩ := hQ q hq
    have hle_b1 : b₁ ≤ step * d + b₂ := le_trans hb (Nat.le_add_left b₂ (step * d))
    have hdiff_eq : (step * d + b₂) - b₁ = step * d + g := by
      have h1 := Nat.sub_add_cancel hb
      have h2 := Nat.sub_add_cancel hle_b1
      dsimp only [g]; linarith
    by_cases hd : q ∣ (step * d + g)
    · simp only [eq_true hd, ↓reduceIte]
      have hsame_f : (Finset.range q).filter (fun j =>
          ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) =
          (Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₁))) := by
        refine Finset.filter_congr fun j _ => ?_
        have hrew : step * j + (step * d + b₂) = (step * j + b₁) + (step * d + g) := by
          have := Nat.sub_add_cancel hb; dsimp only [g]; linarith
        rw [hrew, Nat.dvd_add_left hd]; exact and_self_iff
      rw [hsame_f]
      have hgap1 : ¬ (q ∣ ((b₁ + 1) - b₁)) := by rw [Nat.add_sub_cancel_left]; exact hq_pr.not_dvd_one
      exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b₁ 1) hgap1).2.1
    · simp only [eq_false hd, ↓reduceIte]
      have hnd : ¬ (q ∣ ((step * d + b₂) - b₁)) := by rwa [hdiff_eq]
      exact (affine_single_prime_full_period_counts hq_pr hcop hle_b1 hnd).2.2.2.2
  -- Backward cross-rail C^-(d)
  have hminus : crossRailAutocorrMinus P fM fP d =
      ∏ q ∈ Q, (q - if (q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ)) then 1 else 2) := by
    have hcard : crossRailAutocorrMinus P fM fP d =
        ((Finset.range P).filter (fun j =>
          ∀ q ∈ Q, ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂)))).card := by
      unfold crossRailAutocorrMinus fM fP harmonicSingleOpenInd
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hshift : ∀ q ∈ Q, (q ∣ (step * ((j + d) % P) + b₁)) ↔ (q ∣ (step * j + (step * d + b₁))) := by
        intro q hq
        have hqP : q ∣ P := Finset.dvd_prod_of_mem id hq
        rw [hper_dvd b₁ q ((j + d) % P), Nat.mod_mod_of_dvd (j + d) hqP, ← hper_dvd b₁ q (j + d)]
        have : step * (j + d) + b₁ = step * j + (step * d + b₁) := by ring
        rw [this]
      have hiff : ((∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₁))) ∧
          (∀ q ∈ Q, ¬ (q ∣ (step * j + b₂)))) ↔
          (∀ q ∈ Q, ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) := by
        constructor
        · rintro ⟨h1, h2⟩ q hq; exact ⟨fun hd => h1 q hq ((hshift q hq).mpr hd), h2 q hq⟩
        · intro ha; exact ⟨fun q hq hd => (ha q hq).1 ((hshift q hq).mp hd), fun q hq => (ha q hq).2⟩
      by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₁))
      · by_cases h2 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₂))
        · have h3 := hiff.mp ⟨h1, h2⟩
          simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte, mul_one]
        · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) :=
            fun ha => h2 (hiff.mpr ha).2
          simp only [eq_false h2, eq_false h3, ↓reduceIte, mul_zero]
      · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) :=
          fun ha => h1 (hiff.mpr ha).1
        simp only [eq_false h1, eq_false h3, ↓reduceIte, zero_mul]
    rw [hcard, crt_periodic_filter_card_prod Q hQ_pr
      (fun q j => ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂)))
      (fun q _ j => and_congr (not_congr (hper_dvd (step * d + b₁) q j)) (not_congr (hper_dvd b₂ q j)))]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop, _⟩ := hQ q hq
    have hg_z : (g : ℤ) = (b₂ : ℤ) - (b₁ : ℤ) := Nat.cast_sub hb
    by_cases hd : (q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ))
    · simp only [eq_true hd, ↓reduceIte]
      have hsame_f : (Finset.range q).filter (fun j =>
          ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) =
          (Finset.range q).filter (fun j => ¬ (q ∣ (step * j + b₂))) := by
        refine Finset.filter_congr fun j _ => ?_
        have hiff_d : (q ∣ (step * j + (step * d + b₁))) ↔ (q ∣ (step * j + b₂)) := by
          have hz1 : ((step * j + (step * d + b₁) : ℕ) : ℤ) =
              ((step * j + b₂ : ℕ) : ℤ) + ((step : ℤ) * (d : ℤ) - (g : ℤ)) := by
            push_cast; rw [hg_z]; ring
          constructor
          · intro h1
            have h1z : (q : ℤ) ∣ ((step * j + (step * d + b₁) : ℕ) : ℤ) := by exact_mod_cast h1
            rw [hz1] at h1z
            exact_mod_cast (dvd_add_left hd).mp h1z
          · intro h2
            have h2z : (q : ℤ) ∣ ((step * j + b₂ : ℕ) : ℤ) := by exact_mod_cast h2
            have hsum : (q : ℤ) ∣ ((step * j + b₂ : ℕ) : ℤ) + ((step : ℤ) * (d : ℤ) - (g : ℤ)) :=
              dvd_add h2z hd
            rw [← hz1] at hsum
            exact_mod_cast hsum
        rw [hiff_d]; exact and_self_iff
      rw [hsame_f]
      have hgap1 : ¬ (q ∣ ((b₂ + 1) - b₂)) := by rw [Nat.add_sub_cancel_left]; exact hq_pr.not_dvd_one
      exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b₂ 1) hgap1).2.1
    · simp only [eq_false hd, ↓reduceIte]
      rcases le_total b₂ (step * d + b₁) with hle | hge
      · have hcomm : (Finset.range q).filter (fun j =>
            ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + b₂))) =
            (Finset.range q).filter (fun j =>
            ¬ (q ∣ (step * j + b₂)) ∧ ¬ (q ∣ (step * j + (step * d + b₁)))) :=
          Finset.filter_congr fun _ _ => and_comm
        rw [hcomm]
        have hnd : ¬ (q ∣ ((step * d + b₁) - b₂)) := by
          intro hnat
          have hz : (q : ℤ) ∣ (((step * d + b₁) - b₂ : ℕ) : ℤ) := by exact_mod_cast hnat
          have hsub : (((step * d + b₁) - b₂ : ℕ) : ℤ) = (step : ℤ) * (d : ℤ) - (g : ℤ) := by
            rw [Nat.cast_sub hle, hg_z]; push_cast; ring
          rw [hsub] at hz; exact hd hz
        exact (affine_single_prime_full_period_counts hq_pr hcop hle hnd).2.2.2.2
      · have hnd : ¬ (q ∣ (b₂ - (step * d + b₁))) := by
          intro hnat
          have hz : (q : ℤ) ∣ ((b₂ - (step * d + b₁) : ℕ) : ℤ) := by exact_mod_cast hnat
          have hsub : ((b₂ - (step * d + b₁) : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ) - (g : ℤ)) := by
            rw [Nat.cast_sub hge, hg_z]; push_cast; ring
          rw [hsub] at hz; exact hd (dvd_neg.mp hz)
        exact (affine_single_prime_full_period_counts hq_pr hcop hge hnd).2.2.2.2
  have hge_plus : Tw ≤ crossRailAutocorrPlus P fM fP d := by
    rw [hplus]
    exact Finset.prod_le_prod fun q _ => by
      split_ifs
      · exact Nat.sub_le_sub_left (by norm_num) q
      · exact le_rfl
  have hge_minus : Tw ≤ crossRailAutocorrMinus P fM fP d := by
    rw [hminus]
    exact Finset.prod_le_prod fun q _ => by
      split_ifs
      · exact Nat.sub_le_sub_left (by norm_num) q
      · exact le_rfl
  exact ⟨hplus, hminus, hge_plus, hge_minus⟩

/-- General Fubini cross-rail product expansion on `Finset.range P`:
    `∑_{a < P} N_M(a) * N_P(a) = L * ∑_{a < P} f_M(a) * f_P(a) + ∑_{d=1}^{L-1} (L - d) * (C^+_{M,P}(d) + C^-_{M,P}(d))`. -/
theorem sliding_window_cross_product_autocorr_identity
    {P : ℕ} (hP : 0 < P) (L : ℕ) (fM fP : ℕ → ℕ) :
    (∑ a ∈ Finset.range P, slidingWindowCount P L fM a * slidingWindowCount P L fP a) =
      L * (∑ a ∈ Finset.range P, fM a * fP a) +
      ∑ d ∈ Finset.Ico 1 L, (L - d) *
        (crossRailAutocorrPlus P fM fP d + crossRailAutocorrMinus P fM fP d) := by
  have hshift_lt : ∀ i j : ℕ, i ≤ j →
      (∑ a ∈ Finset.range P, fM ((a + i) % P) * fP ((a + j) % P)) =
      crossRailAutocorrPlus P fM fP (j - i) := by
    intro i j hij
    have hmod_step : ∀ a : ℕ, fM ((a + i) % P) * fP ((a + j) % P) =
        fM ((a + i) % P) * fP (((a + i) % P + (j - i)) % P) := by
      intro a; congr 2
      have hsub : a + i + (j - i) = a + j := by linarith [Nat.sub_add_cancel hij]
      rw [Nat.add_mod ((a + i) % P) (j - i) P, Nat.mod_mod, ← Nat.add_mod, hsub]
    rw [Finset.sum_congr rfl fun a _ => hmod_step a]
    exact sum_range_cyclic_shift hP i (fun x => fM x * fP ((x + (j - i)) % P))
  have hshift_gt : ∀ i j : ℕ, j ≤ i →
      (∑ a ∈ Finset.range P, fM ((a + i) % P) * fP ((a + j) % P)) =
      crossRailAutocorrMinus P fM fP (i - j) := by
    intro i j hji
    have hmod_step : ∀ a : ℕ, fM ((a + i) % P) * fP ((a + j) % P) =
        fM (((a + j) % P + (i - j)) % P) * fP ((a + j) % P) := by
      intro a; congr 2
      have hsub : a + j + (i - j) = a + i := by linarith [Nat.sub_add_cancel hji]
      rw [Nat.add_mod ((a + j) % P) (i - j) P, Nat.mod_mod, ← Nat.add_mod, hsub]
    rw [Finset.sum_congr rfl fun a _ => hmod_step a]
    exact sum_range_cyclic_shift hP j (fun x => fM ((x + (i - j)) % P) * fP x)
  have hexp : (∑ a ∈ Finset.range P, slidingWindowCount P L fM a * slidingWindowCount P L fP a) =
      ∑ p ∈ Finset.range L ×ˢ Finset.range L,
        ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P) := by
    have hprod : ∀ a ∈ Finset.range P,
        slidingWindowCount P L fM a * slidingWindowCount P L fP a =
        ∑ p ∈ Finset.range L ×ˢ Finset.range L, fM ((a + p.1) % P) * fP ((a + p.2) % P) := by
      intro a _
      unfold slidingWindowCount
      rw [Finset.sum_mul, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hprod, Finset.sum_comm]
  rw [hexp]
  set S := Finset.range L ×ˢ Finset.range L
  set S_eq := S.filter (fun p => p.1 = p.2)
  set S_lt := S.filter (fun p => p.1 < p.2)
  set S_gt := S.filter (fun p => p.2 < p.1)
  have hpart1 : (∑ p ∈ S, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      (∑ p ∈ S_eq, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) +
      (∑ p ∈ S.filter (fun p => ¬ (p.1 = p.2)),
        ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = p.2) _).symm
  have hpart2 : (∑ p ∈ S.filter (fun p => ¬ (p.1 = p.2)),
        ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      (∑ p ∈ S_lt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) +
      (∑ p ∈ S_gt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ (p.1 = p.2)))
      (fun p => p.1 < p.2) (fun p => ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P))).symm
    have hf1 : (S.filter (fun p => ¬ (p.1 = p.2))).filter (fun p => p.1 < p.2) = S_lt := by
      ext p; simp only [S_lt, Finset.mem_filter]; constructor
      · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
      · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, ne_of_lt hlt⟩, hlt⟩
    have hf2 : (S.filter (fun p => ¬ (p.1 = p.2))).filter (fun p => ¬ (p.1 < p.2)) = S_gt := by
      ext p; simp only [S_gt, Finset.mem_filter]; constructor
      · rintro ⟨⟨hp, hne⟩, hnlt⟩
        exact ⟨hp, lt_of_le_of_ne (Nat.le_of_not_gt hnlt) (Ne.symm hne)⟩
      · rintro ⟨hp, hgt⟩
        exact ⟨⟨hp, ne_of_gt hgt⟩, not_lt.mpr (le_of_lt hgt)⟩
    rw [hf1, hf2] at hsplit; exact hsplit
  have hdiag : (∑ p ∈ S_eq, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      L * (∑ a ∈ Finset.range P, fM a * fP a) := by
    have hbij : (∑ p ∈ S_eq, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
        ∑ _i ∈ Finset.range L, ∑ a ∈ Finset.range P, fM a * fP a := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
        dsimp only at heq
        have he1 := (Finset.mem_filter.mp h1).2
        have he2 := (Finset.mem_filter.mp h2).2
        exact Prod.ext heq (by linarith)
      · intro i hi
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩
      · intro p hp
        have he := (Finset.mem_filter.mp hp).2
        rw [← he]
        exact sum_range_cyclic_shift hP p.1 (fun x => fM x * fP x)
    rw [hbij, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hlt_eq : (∑ p ∈ S_lt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      ∑ d ∈ Finset.Ico 1 L, (L - d) * crossRailAutocorrPlus P fM fP d := by
    have hbij : (∑ p ∈ S_lt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
        ∑ d ∈ Finset.Ico 1 L, ∑ _i ∈ Finset.range (L - d), crossRailAutocorrPlus P fM fP d := by
      trans (∑ x ∈ (Finset.Ico 1 L).sigma (fun d => Finset.range (L - d)),
          crossRailAutocorrPlus P fM fP x.1)
      · refine Finset.sum_bij (fun p _ => (⟨p.2 - p.1, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hp
          obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hmem
          have hiL : i < L := Finset.mem_range.mp hi
          have hjL : j < L := Finset.mem_range.mp hj
          have hsub : i + (j - i) = j := by linarith [Nat.sub_add_cancel (le_of_lt hlt)]
          refine Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩,
            Finset.mem_range.mpr ?_⟩
          have hsub2 := Nat.sub_add_cancel (show j - i ≤ L by linarith)
          linarith
        · rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
          have hlt1 : i1 < j1 := (Finset.mem_filter.mp h1).2
          have hlt2 : i2 < j2 := (Finset.mem_filter.mp h2).2
          have hd_eq : j1 - i1 = j2 - i2 := congrArg Sigma.fst heq
          have hi_eq : i1 = i2 := by have h := congrArg Sigma.snd heq; simpa using h
          have h1' := Nat.sub_add_cancel (le_of_lt hlt1)
          have h2' := Nat.sub_add_cancel (le_of_lt hlt2)
          exact Prod.ext hi_eq (by linarith)
        · rintro ⟨d, i⟩ hdi
          obtain ⟨hd, hi⟩ := Finset.mem_sigma.mp hdi
          obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
          have hi_lt : i < L - d := Finset.mem_range.mp hi
          have hsub := Nat.sub_add_cancel (le_of_lt hdL)
          refine ⟨(i, i + d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by linarith), Finset.mem_range.mpr (by linarith)⟩,
            by linarith⟩, ?_⟩
          ext
          · exact Nat.add_sub_cancel_left i d
          · simp
        · rintro ⟨i, j⟩ hp
          exact hshift_lt i j (le_of_lt (Finset.mem_filter.mp hp).2)
      · exact Finset.sum_sigma (Finset.Ico 1 L) (fun d => Finset.range (L - d))
          (fun x => crossRailAutocorrPlus P fM fP x.1)
    rw [hbij]
    exact Finset.sum_congr rfl fun d _ => by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hgt_eq : (∑ p ∈ S_gt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
      ∑ d ∈ Finset.Ico 1 L, (L - d) * crossRailAutocorrMinus P fM fP d := by
    have hbij : (∑ p ∈ S_gt, ∑ a ∈ Finset.range P, fM ((a + p.1) % P) * fP ((a + p.2) % P)) =
        ∑ d ∈ Finset.Ico 1 L, ∑ _j ∈ Finset.range (L - d), crossRailAutocorrMinus P fM fP d := by
      trans (∑ x ∈ (Finset.Ico 1 L).sigma (fun d => Finset.range (L - d)),
          crossRailAutocorrMinus P fM fP x.1)
      · refine Finset.sum_bij (fun p _ => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hp
          obtain ⟨hmem, hgt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hmem
          have hiL : i < L := Finset.mem_range.mp hi
          have hjL : j < L := Finset.mem_range.mp hj
          have hsub : j + (i - j) = i := by linarith [Nat.sub_add_cancel (le_of_lt hgt)]
          refine Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩,
            Finset.mem_range.mpr ?_⟩
          have hsub2 := Nat.sub_add_cancel (show i - j ≤ L by linarith)
          linarith
        · rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
          have hgt1 : j1 < i1 := (Finset.mem_filter.mp h1).2
          have hgt2 : j2 < i2 := (Finset.mem_filter.mp h2).2
          have hd_eq : i1 - j1 = i2 - j2 := congrArg Sigma.fst heq
          have hj_eq : j1 = j2 := by have h := congrArg Sigma.snd heq; simpa using h
          have h1' := Nat.sub_add_cancel (le_of_lt hgt1)
          have h2' := Nat.sub_add_cancel (le_of_lt hgt2)
          exact Prod.ext (by linarith) hj_eq
        · rintro ⟨d, j⟩ hdj
          obtain ⟨hd, hj⟩ := Finset.mem_sigma.mp hdj
          obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
          have hj_lt : j < L - d := Finset.mem_range.mp hj
          have hsub := Nat.sub_add_cancel (le_of_lt hdL)
          refine ⟨(j + d, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by linarith), Finset.mem_range.mpr (by linarith)⟩,
            by linarith⟩, ?_⟩
          ext
          · exact Nat.add_sub_cancel_left j d
          · simp
        · rintro ⟨i, j⟩ hp
          exact hshift_gt i j (le_of_lt (Finset.mem_filter.mp hp).2)
      · exact Finset.sum_sigma (Finset.Ico 1 L) (fun d => Finset.range (L - d))
          (fun x => crossRailAutocorrMinus P fM fP x.1)
    rw [hbij]
    exact Finset.sum_congr rfl fun d _ => by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hpart1, hpart2, hdiag, hlt_eq, hgt_eq, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun d _ => (mul_add _ _ _).symm

/-- **`R8.4`:** Exact Window-Clipped Bilateral Covariance Period-Sum Law & Single-Hit Zero-Drift Theorem:
    1. Pointwise identity: `Δ_corr(a) = L * Jb(a) - Tm(a) * Tp(a) = L * N_Tw(a) - N_M(a) * N_P(a)`;
    2. Exact period-sum law:
       `∑_{a < P} Δ_corr(a) = ∑_{d=1}^{L-1} (L - d) * (2 * Tw - C^+_{M,P}(d) - C^-_{M,P}(d)) ≤ 0`;
    3. **Single-Hit Zero-Drift Law:** whenever `∀ q ∈ Q, step * L + (b₂ - b₁) < q` and
       `∀ d ∈ Ico 1 L, step * d ≠ b₂ - b₁`, `∑_{a < P} Δ_corr(a) = 0` EXACTLY! -/
theorem window_bilateral_covariance_exact_period_sum_and_zero_drift
    (Q : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let fM := harmonicSingleOpenInd Q step b₁
    let fP := harmonicSingleOpenInd Q step b₂
    let fTw := harmonicBothOpenInd Q step b₁ b₂
    (∀ a : ℕ,
      let NM := slidingWindowCount P L fM a
      let NP := slidingWindowCount P L fP a
      let NTw := slidingWindowCount P L fTw a
      (L : ℤ) * ((L : ℤ) - (NM : ℤ) - (NP : ℤ) + (NTw : ℤ)) -
        ((L : ℤ) - (NM : ℤ)) * ((L : ℤ) - (NP : ℤ)) =
        windowBilateralCovInt P L fM fP fTw a) ∧
    (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) =
      ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
        (2 * (Tw : ℤ) - (crossRailAutocorrPlus P fM fP d : ℤ) -
          (crossRailAutocorrMinus P fM fP d : ℤ)) ∧
    (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) ≤ 0 ∧
    ((∀ q ∈ Q, step * L + (b₂ - b₁) < q) →
     (∀ d ∈ Finset.Ico 1 L, step * d ≠ b₂ - b₁) →
     (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) = 0) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set g := b₂ - b₁
  set fM := harmonicSingleOpenInd Q step b₁
  set fP := harmonicSingleOpenInd Q step b₂
  set fTw := harmonicBothOpenInd Q step b₁ b₂
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hpoint : ∀ a : ℕ,
      (L : ℤ) * ((L : ℤ) - (slidingWindowCount P L fM a : ℤ) -
          (slidingWindowCount P L fP a : ℤ) + (slidingWindowCount P L fTw a : ℤ)) -
        ((L : ℤ) - (slidingWindowCount P L fM a : ℤ)) *
          ((L : ℤ) - (slidingWindowCount P L fP a : ℤ)) =
        windowBilateralCovInt P L fM fP fTw a := by
    intro a; unfold windowBilateralCovInt; ring
  have hf_mul : ∀ j : ℕ, fM j * fP j = fTw j := by
    intro j
    unfold fM fP fTw harmonicSingleOpenInd harmonicBothOpenInd
    have hiff : ((∀ q ∈ Q, ¬ (q ∣ (step * j + b₁))) ∧ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₂)))) ↔
        (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) :=
      ⟨fun ⟨h1, h2⟩ q hq => ⟨h1 q hq, h2 q hq⟩, fun h => ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩⟩
    by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁))
    · by_cases h2 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₂))
      · have h3 := hiff.mp ⟨h1, h2⟩
        simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte, mul_one]
      · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) :=
          fun ha => h2 (hiff.mpr ha).2
        simp only [eq_false h2, eq_false h3, ↓reduceIte, mul_zero]
    · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) :=
        fun ha => h1 (hiff.mpr ha).1
      simp only [eq_false h1, eq_false h3, ↓reduceIte, zero_mul]
  have hSf_Tw : periodicTotal P fTw = Tw :=
    (closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ).1
  have hsum_Tw : (∑ a ∈ Finset.range P, (slidingWindowCount P L fTw a : ℤ)) = (L : ℤ) * (Tw : ℤ) := by
    have h01 : ∀ j < P, fTw j = 0 ∨ fTw j = 1 := fun j _ => by
      unfold fTw harmonicBothOpenInd; split_ifs <;> simp
    have hnat := (sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos fTw h01).1
    rw [hSf_Tw] at hnat
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fTw a : ℕ) : ℤ) = ((L * Tw : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sum, Nat.cast_mul] at hz; exact hz
  have hsum_MP : (∑ a ∈ Finset.range P,
      (slidingWindowCount P L fM a : ℤ) * (slidingWindowCount P L fP a : ℤ)) =
      (L : ℤ) * (Tw : ℤ) + ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
        ((crossRailAutocorrPlus P fM fP d : ℤ) + (crossRailAutocorrMinus P fM fP d : ℤ)) := by
    have hnat := sliding_window_cross_product_autocorr_identity hP_pos L fM fP
    have hdiag_eq : (∑ a ∈ Finset.range P, fM a * fP a) = Tw := by
      rw [Finset.sum_congr rfl fun a _ => hf_mul a]; exact hSf_Tw
    rw [hdiag_eq] at hnat
    have hz : ((∑ a ∈ Finset.range P, slidingWindowCount P L fM a * slidingWindowCount P L fP a : ℕ) : ℤ) =
        ((L * Tw + ∑ d ∈ Finset.Ico 1 L, (L - d) *
          (crossRailAutocorrPlus P fM fP d + crossRailAutocorrMinus P fM fP d) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at hz
    simpa only [Nat.cast_mul, Nat.cast_add] using hz
  have hL2_tri : (L : ℤ) ^ 2 - (L : ℤ) = 2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) := by
    have hnat := two_mul_sum_Ico_sub L
    have hz : ((2 * ∑ d ∈ Finset.Ico 1 L, (L - d) : ℕ) : ℤ) = ((L * (L - 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hz
    have hL2 : ((L * (L - 1) : ℕ) : ℤ) + (L : ℤ) = (L : ℤ) ^ 2 := by
      cases L with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel k 1]; push_cast; ring
    linarith
  have hsum_eq : (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) =
      ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
        (2 * (Tw : ℤ) - (crossRailAutocorrPlus P fM fP d : ℤ) -
          (crossRailAutocorrMinus P fM fP d : ℤ)) := by
    unfold windowBilateralCovInt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Tw, hsum_MP]
    have htw_tri : (L : ℤ) * ((L : ℤ) * (Tw : ℤ)) - (L : ℤ) * (Tw : ℤ) =
        ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (2 * (Tw : ℤ)) := by
      rw [← Finset.sum_mul]
      linear_combination (Tw : ℤ) * hL2_tri
    have hsub_sum :
        (∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * (2 * (Tw : ℤ))) -
        (∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
          ((crossRailAutocorrPlus P fM fP d : ℤ) + (crossRailAutocorrMinus P fM fP d : ℤ))) =
        ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) *
          (2 * (Tw : ℤ) - (crossRailAutocorrPlus P fM fP d : ℤ) -
            (crossRailAutocorrMinus P fM fP d : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    linarith
  have hle0 : (∑ a ∈ Finset.range P, windowBilateralCovInt P L fM fP fTw a) ≤ 0 := by
    rw [hsum_eq]
    refine Finset.sum_nonpos fun d _ => ?_
    have hcr := closed_form_crt_cross_rail_autocorrelations Q hb d hQ
    have h1 : (Tw : ℤ) ≤ (crossRailAutocorrPlus P fM fP d : ℤ) := by exact_mod_cast hcr.2.2.1
    have h2 : (Tw : ℤ) ≤ (crossRailAutocorrMinus P fM fP d : ℤ) := by exact_mod_cast hcr.2.2.2
    have hnn : (0 : ℤ) ≤ ((L - d : ℕ) : ℤ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨hpoint, hsum_eq, hle0, fun hcut hne_g => ?_⟩
  rw [hsum_eq]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hcr := closed_form_crt_cross_rail_autocorrelations Q hb d hQ
  have hnd_all : ∀ q ∈ Q, ¬ (q ∣ (step * d + g)) ∧ ¬ ((q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ))) := by
    intro q hq
    have hstep : 0 < step := by
      rcases Nat.eq_zero_or_pos step with rfl | hpos
      · exfalso; have hq1 : q = 1 := by simpa [Nat.Coprime] using (hQ q hq).2.2.1
        linarith [(hQ q hq).2.1]
      · exact hpos
    have hq_cut := hcut q hq
    have hsd_lt : step * d + g < q := by
      have : step * d ≤ step * L := Nat.mul_le_mul_left step (le_of_lt (Finset.mem_Ico.mp hd).2)
      linarith
    have hnd_p : ¬ (q ∣ (step * d + g)) := by
      intro h
      have hpos : 0 < step * d + g := by
        have hd1 := (Finset.mem_Ico.mp hd).1; nlinarith
      linarith [Nat.le_of_dvd hpos h]
    have hnd_m : ¬ ((q : ℤ) ∣ ((step : ℤ) * (d : ℤ) - (g : ℤ))) := by
      intro h
      rcases lt_or_gt_of_ne (hne_g d hd) with hlt | hgt
      · have hneg : (q : ℤ) ∣ (g : ℤ) - (step : ℤ) * (d : ℤ) := by
          have : (g : ℤ) - (step : ℤ) * (d : ℤ) = -((step : ℤ) * (d : ℤ) - (g : ℤ)) := by ring
          rw [this]; exact dvd_neg.mpr h
        have hsub : ((g - step * d : ℕ) : ℤ) = (g : ℤ) - (step : ℤ) * (d : ℤ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; rfl
        rw [← hsub] at hneg
        have hnat : q ∣ g - step * d := by exact_mod_cast hneg
        linarith [Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hnat, Nat.sub_le g (step * d)]
      · have hsub : ((step * d - g : ℕ) : ℤ) = (step : ℤ) * (d : ℤ) - (g : ℤ) := by
          rw [Nat.cast_sub (le_of_lt hgt)]; push_cast; rfl
        rw [← hsub] at h
        have hnat : q ∣ step * d - g := by exact_mod_cast h
        linarith [Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hnat, Nat.sub_le (step * d) g]
    exact ⟨hnd_p, hnd_m⟩
  have hcp : crossRailAutocorrPlus P fM fP d = Tw := by
    rw [hcr.1]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hnd1 := (hnd_all q hq).1; dsimp only [g] at hnd1
    simp only [eq_false hnd1, ↓reduceIte]
  have hcm : crossRailAutocorrMinus P fM fP d = Tw := by
    rw [hcr.2.1]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hnd2 := (hnd_all q hq).2; dsimp only [g] at hnd2
    simp only [eq_false hnd2, ↓reduceIte]
  rw [hcp, hcm]; ring


end

end ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCovPrelims
