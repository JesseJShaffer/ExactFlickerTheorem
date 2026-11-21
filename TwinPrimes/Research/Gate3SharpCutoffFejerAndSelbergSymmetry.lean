module

public import TwinPrimes.Research.Gate3CrossRailCorrelationAndResonantBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Gate3SharpCutoffFejerAndSelbergSymmetry

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
open ExactFlickerTheorem.TwinPrimes.Research.Gate3CrossRailCorrelationAndResonantBounds

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: GCD-REDUCED SHARP SINGLE-HIT CUTOFF & HALF-SIZE RESONANT CORE
-- ============================================================================

/-- Single-prime Fejér-weighted step kernel sum `F_q(L) = ∑_{1 ≤ d < L} (L - d) * w_q(d)`. -/
def singlePrimeFejerKernel (step g q L : ℕ) : ℤ :=
  ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ) * onePrimeStepKernel step g q d

/-- Arithmetic-progression Fejér-weighted kernel sum modulo `M`:
    `Φ_q(L; M, α) = ∑_{1 ≤ d < L, d % M = α} (L - d) * w_q(d)`. -/
def progFejerSum (step g q M α L : ℕ) : ℤ :=
  ∑ d ∈ (Finset.Ico 1 L).filter (fun d => d % M = α),
    ((L - d : ℕ) : ℤ) * onePrimeStepKernel step g q d

/-- Symmetric mirror-pair progression sum `Ψ_q(L; M, α) = Φ_q(L; M, α) + Φ_q(L; M, M - α)`. -/
def mirrorPairFejerSum (step g q M α L : ℕ) : ℤ :=
  progFejerSum step g q M α L + progFejerSum step g q M (M - α) L

/-- **`R9.1a`:** GCD-Reduced Sharp Single-Hit Cutoff:
    whenever `step = c * step'`, `g = c * g'`, `Nat.Coprime c q`, `0 < step'`,
    `step' * (L - 1) + g' < q`, and `∀ d ∈ Ico 1 L, step' * d ≠ g'`,
    EVERY lag `d ∈ Ico 1 L` is strictly non-resonant (`twinAutocorrForbiddenCount step g q d = 4`)!
    For `6k ± 1` (`c = 2, step' = 3, g' = 1`), this cuts the single-hit threshold in HALF
    from `6 * L + 2 < q` down to `3 * L ≤ q + 1`! -/
theorem gcd_reduced_single_hit_forbidden_count
    {c step' g' q L d : ℕ} (hstep' : 0 < step') (hcop_c : Nat.Coprime c q)
    (hcut : step' * (L - 1) + g' < q) (hd : d ∈ Finset.Ico 1 L) (hne_g' : step' * d ≠ g') :
    twinAutocorrForbiddenCount (c * step') (c * g') q d = 4 := by
  obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
  have hd_le : d ≤ L - 1 := by
    have hL1 : 1 ≤ L := le_trans hd1 (le_of_lt hdL)
    have := Nat.sub_add_cancel hL1
    linarith
  have hsd_le : step' * d ≤ step' * (L - 1) := Nat.mul_le_mul_left step' hd_le
  have hd_lt_q : d < q := by
    have h1 : d ≤ step' * d := Nat.le_mul_of_pos_left d hstep'
    linarith
  have hnd_d : ¬ (q ∣ d) := fun h => by linarith [Nat.le_of_dvd (by linarith) h]
  have hsd_lt : step' * d + g' < q := by linarith
  have hnd_plus : ¬ ((q : ℤ) ∣ ((c * step' : ℕ) : ℤ) * (d : ℤ) + ((c * g' : ℕ) : ℤ)) := by
    intro h
    have hrew : ((c * step' : ℕ) : ℤ) * (d : ℤ) + ((c * g' : ℕ) : ℤ) =
        ((c * (step' * d + g') : ℕ) : ℤ) := by push_cast; ring
    rw [hrew] at h
    have hnat : q ∣ c * (step' * d + g') := by exact_mod_cast h
    have hdiv : q ∣ step' * d + g' := hcop_c.symm.dvd_of_dvd_mul_left hnat
    have hpos : 0 < step' * d + g' := by nlinarith
    linarith [Nat.le_of_dvd hpos hdiv]
  have hnd_minus : ¬ ((q : ℤ) ∣ ((c * step' : ℕ) : ℤ) * (d : ℤ) - ((c * g' : ℕ) : ℤ)) := by
    intro h
    rcases lt_or_gt_of_ne hne_g' with hlt | hgt
    · have hneg : (q : ℤ) ∣ ((c * g' : ℕ) : ℤ) - ((c * step' : ℕ) : ℤ) * (d : ℤ) := by
        have : ((c * g' : ℕ) : ℤ) - ((c * step' : ℕ) : ℤ) * (d : ℤ) =
            -(((c * step' : ℕ) : ℤ) * (d : ℤ) - ((c * g' : ℕ) : ℤ)) := by ring
        rw [this]; exact dvd_neg.mpr h
      have hsub : ((c * (g' - step' * d) : ℕ) : ℤ) =
          ((c * g' : ℕ) : ℤ) - ((c * step' : ℕ) : ℤ) * (d : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
      rw [← hsub] at hneg
      have hnat : q ∣ c * (g' - step' * d) := by exact_mod_cast hneg
      have hdiv : q ∣ g' - step' * d := hcop_c.symm.dvd_of_dvd_mul_left hnat
      have hg_lt : g' < q := by linarith [Nat.zero_le (step' * d)]
      linarith [Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv, Nat.sub_le g' (step' * d)]
    · have hsub : ((c * (step' * d - g') : ℕ) : ℤ) =
          ((c * step' : ℕ) : ℤ) * (d : ℤ) - ((c * g' : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hgt)]; push_cast; ring
      rw [← hsub] at h
      have hnat : q ∣ c * (step' * d - g') := by exact_mod_cast h
      have hdiv : q ∣ step' * d - g' := hcop_c.symm.dvd_of_dvd_mul_left hnat
      linarith [Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdiv, Nat.sub_le (step' * d) g']
  unfold twinAutocorrForbiddenCount
  have hor : ¬ (((q : ℤ) ∣ ((c * step' : ℕ) : ℤ) * (d : ℤ) - ((c * g' : ℕ) : ℤ)) ∨
                ((q : ℤ) ∣ ((c * step' : ℕ) : ℤ) * (d : ℤ) + ((c * g' : ℕ) : ℤ))) :=
    not_or.mpr ⟨hnd_minus, hnd_plus⟩
  simp only [eq_false hnd_d, eq_false hor, ↓reduceIte]

/-- **`R9.1b`:** GCD-Reduced Bisected Sub-Poisson Convex Inheritance & Sharp `3L` Twin-Prime Cutoff:
    upgrades `R7.6` so that ANY disjoint `Q₂` with `step' * (L - 1) + g' < q` inherits
    `Fano(Q₁) ≤ 1 ⇒ Fano(Q₁ ∪ Q₂) ≤ 1` FOREVER (cutting the `6k ± 1` resonant core in HALF to `3 * L ≤ q + 1`)! -/
theorem gcd_reduced_bisected_sub_poisson_convex_inheritance
    (Q₁ Q₂ : Finset ℕ) {c step' g' b₁ b₂ L : ℕ} (hdisj : Disjoint Q₁ Q₂)
    (hb : b₁ ≤ b₂) (hg : b₂ - b₁ = c * g') (hstep' : 0 < step')
    (hQ1 : ∀ q ∈ Q₁, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime (c * step') q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQ2 : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime (c * step') q ∧ ¬ (q ∣ (b₂ - b₁)) ∧
      step' * (L - 1) + g' < q)
    (hne_g' : ∀ d ∈ Finset.Ico 1 L, step' * d ≠ g') :
    let step := c * step'
    let P₁ := ∏ q ∈ Q₁, q
    let Tw₁ := ∏ q ∈ Q₁, (q - 2)
    let P₂ := ∏ q ∈ Q₂, q
    let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let Q := Q₁ ∪ Q₂
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let f1 := harmonicBothOpenInd Q₁ step b₁ b₂
    let f12 := harmonicBothOpenInd Q step b₁ b₂
    let S_zero := (Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)
    windowClippingVarianceInt P L f12 ≤
      (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Tw₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) ∧
    (windowClippingVarianceInt P₁ L f1 ≤ (P₁ : ℤ) ^ 2 * (L : ℤ) * (Tw₁ : ℤ) →
      windowClippingVarianceInt P L f12 ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) ∧
      (0 < L → S_zero.card * (L * Tw) ≤ P ^ 2)) := by
  dsimp only
  set step := c * step'
  set P₁ := ∏ q ∈ Q₁, q
  set Tw₁ := ∏ q ∈ Q₁, (q - 2)
  set P₂ := ∏ q ∈ Q₂, q
  set Tw₂ := ∏ q ∈ Q₂, (q - 2)
  set Q := Q₁ ∪ Q₂
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set C4₂ := ∏ q ∈ Q₂, (q - 4)
  set f1 := harmonicBothOpenInd Q₁ step b₁ b₂
  set f12 := harmonicBothOpenInd Q step b₁ b₂
  have hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact hQ1 q h1
    · exact ⟨(hQ2 q h2).1, (hQ2 q h2).2.1, (hQ2 q h2).2.2.1, (hQ2 q h2).2.2.2.1⟩
  have hP_mul : P = P₁ * P₂ := Finset.prod_union hdisj
  have hTw_mul : Tw = Tw₁ * Tw₂ := Finset.prod_union hdisj
  have hcrit1 := closed_form_harmonic_window_survival_and_zero_desert_criterion Q₁ (L := L) hb hQ1
  have hcrit12 := closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ
  set S1 := ∑ d ∈ Finset.Ico 1 L, (L - d) *
    ∏ q ∈ Q₁, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)
  set S12 := ∑ d ∈ Finset.Ico 1 L, (L - d) *
    ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)
  have hS12_eq : S12 = S1 * C4₂ := by
    dsimp only [S12, S1, C4₂]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.prod_union hdisj, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    have hcop_c : Nat.Coprime c q := (Nat.coprime_mul_iff_left.mp (hQ2 q hq).2.2.1).1
    rw [hg, gcd_reduced_single_hit_forbidden_count hstep' hcop_c (hQ2 q hq).2.2.2.2 hd (hne_g' d hd)]
  have hPC4_le : P₂ * C4₂ ≤ Tw₂ ^ 2 := by
    dsimp only [P₂, C4₂, Tw₂]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun q hq =>
      le_of_lt (crt_autocorr_generic_anti_bunching_and_resonance_laws (hQ2 q hq).2.1).1.2
  have hPC4_z : (P₂ : ℤ) * (C4₂ : ℤ) ≤ (Tw₂ : ℤ) ^ 2 := by
    have hz : ((P₂ * C4₂ : ℕ) : ℤ) ≤ ((Tw₂ ^ 2 : ℕ) : ℤ) := by exact_mod_cast hPC4_le
    rw [Nat.cast_mul, Nat.cast_pow] at hz; exact hz
  have hvar1 : windowClippingVarianceInt P₁ L f1 =
      (P₁ : ℤ) ^ 2 * ((L : ℤ) * (Tw₁ : ℤ) + 2 * (S1 : ℤ)) - (P₁ : ℤ) * ((L : ℤ) * (Tw₁ : ℤ)) ^ 2 := by
    rw [hcrit1.2.2.1]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rfl
  have hvar12 : windowClippingVarianceInt P L f12 =
      (P : ℤ) ^ 2 * ((L : ℤ) * (Tw : ℤ) + 2 * ((S1 : ℤ) * (C4₂ : ℤ))) -
      (P : ℤ) * ((L : ℤ) * (Tw : ℤ)) ^ 2 := by
    rw [hcrit12.2.2.1, hS12_eq]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rfl
  have hPz : (P : ℤ) = (P₁ : ℤ) * (P₂ : ℤ) := by exact_mod_cast hP_mul
  have hTwz : (Tw : ℤ) = (Tw₁ : ℤ) * (Tw₂ : ℤ) := by exact_mod_cast hTw_mul
  have hdiff_id :
      (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Tw₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) -
      windowClippingVarianceInt P L f12 =
      2 * (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (S1 : ℤ) * ((Tw₂ : ℤ) ^ 2 - (P₂ : ℤ) * (C4₂ : ℤ)) := by
    rw [hvar1, hvar12, hPz, hTwz]; ring
  have hmain : windowClippingVarianceInt P L f12 ≤
      (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Tw₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) := by
    have hnn : (0 : ℤ) ≤ 2 * (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (S1 : ℤ) * ((Tw₂ : ℤ) ^ 2 - (P₂ : ℤ) * (C4₂ : ℤ)) := by
      have h1 : (0 : ℤ) ≤ (Tw₂ : ℤ) ^ 2 - (P₂ : ℤ) * (C4₂ : ℤ) := by linarith
      positivity
    linarith
  refine ⟨hmain, fun hsub1 => ?_⟩
  have hsub12 : windowClippingVarianceInt P L f12 ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) := by
    have hmul_le : (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 ≤
        (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (Tw₁ : ℤ)) :=
      mul_le_mul_of_nonneg_left hsub1 (by positivity)
    have hsum_eq :
        (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (Tw₁ : ℤ)) +
        (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Tw₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) =
        (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) := by
      rw [hPz, hTwz]; ring
    linarith
  refine ⟨hsub12, fun hLpos => ?_⟩
  have hcheb := hcrit12.2.2.2.2.1
  rw [← hcrit12.2.2.1] at hcheb
  have hle_z : (((Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)).card : ℤ) *
      ((L : ℤ) * (Tw : ℤ)) ^ 2 ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) := le_trans hcheb hsub12
  have hTw_pos : 0 < Tw := Finset.prod_pos fun q hq => by
    have hq5 := (hQ q hq).2.1
    linarith [Nat.sub_add_cancel (show 2 ≤ q by linarith)]
  have hLT_pos : (0 : ℤ) < (L : ℤ) * (Tw : ℤ) := by exact_mod_cast Nat.mul_pos hLpos hTw_pos
  have hcancel : (((Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)).card : ℤ) *
      ((L : ℤ) * (Tw : ℤ)) ≤ (P : ℤ) ^ 2 := by
    have h1 : (0 : ℤ) ≤ ((L : ℤ) * (Tw : ℤ)) *
        ((P : ℤ) ^ 2 -
          (((Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)).card : ℤ) *
            ((L : ℤ) * (Tw : ℤ))) := by linarith
    have h2 := nonneg_of_mul_nonneg_right h1 hLT_pos
    linarith
  have hz : ((((Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)).card * (L * Tw) : ℕ) : ℤ) ≤
      ((P ^ 2 : ℕ) : ℤ) := by
    push_cast; exact hcancel
  exact_mod_cast hz

/-- **`R9.1c`:** Sharp `3 * L ≤ q + 1` Twin-Prime (`6k ± 1`) Specialization of `R9.1b`:
    cuts the resonant core `Q₁` in HALF (`q ≤ 3 * L - 2`) unconditionally! -/
theorem twin_6k_half_resonant_core_sub_poisson_inheritance
    (Q₁ Q₂ : Finset ℕ) {b₁ b₂ L : ℕ} (hdisj : Disjoint Q₁ Q₂) (hb : b₁ ≤ b₂) (hg : b₂ - b₁ = 2)
    (hQ1 : ∀ q ∈ Q₁, Nat.Prime q ∧ 5 ≤ q)
    (hQ2 : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ 3 * L ≤ q + 1) :
    let P₁ := ∏ q ∈ Q₁, q
    let Tw₁ := ∏ q ∈ Q₁, (q - 2)
    let Q := Q₁ ∪ Q₂
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let f1 := harmonicBothOpenInd Q₁ 6 b₁ b₂
    let f12 := harmonicBothOpenInd Q 6 b₁ b₂
    windowClippingVarianceInt P₁ L f1 ≤ (P₁ : ℤ) ^ 2 * (L : ℤ) * (Tw₁ : ℤ) →
      windowClippingVarianceInt P L f12 ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) := by
  have hcop6 : ∀ q : ℕ, Nat.Prime q → 5 ≤ q → Nat.Coprime (2 * 3) q := by
    intro q hqp hq5
    have h2 : Nat.Coprime 2 q :=
      (hqp.coprime_iff_not_dvd.mpr fun h => by linarith [Nat.le_of_dvd (by norm_num) h]).symm
    have h3 : Nat.Coprime 3 q :=
      (hqp.coprime_iff_not_dvd.mpr fun h => by linarith [Nat.le_of_dvd (by norm_num) h]).symm
    exact Nat.Coprime.mul_left h2 h3
  have hnd2 : ∀ q : ℕ, 5 ≤ q → ¬ (q ∣ (b₂ - b₁)) := by
    intro q hq5 h; rw [hg] at h; linarith [Nat.le_of_dvd (by norm_num) h]
  have hQ1' : ∀ q ∈ Q₁, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime (2 * 3) q ∧ ¬ (q ∣ (b₂ - b₁)) :=
    fun q hq => ⟨(hQ1 q hq).1, (hQ1 q hq).2, hcop6 q (hQ1 q hq).1 (hQ1 q hq).2, hnd2 q (hQ1 q hq).2⟩
  have hQ2' : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime (2 * 3) q ∧ ¬ (q ∣ (b₂ - b₁)) ∧
      3 * (L - 1) + 1 < q := by
    intro q hq
    refine ⟨(hQ2 q hq).1, (hQ2 q hq).2.1, hcop6 q (hQ2 q hq).1 (hQ2 q hq).2.1,
      hnd2 q (hQ2 q hq).2.1, ?_⟩
    have hcut := (hQ2 q hq).2.2
    cases L with
    | zero => simp; linarith [(hQ2 q hq).2.1]
    | succ k => rw [Nat.add_sub_cancel]; linarith
  have hne : ∀ d ∈ Finset.Ico 1 L, 3 * d ≠ 1 := by
    intro d hd; have hd1 := (Finset.mem_Ico.mp hd).1; linarith
  dsimp only
  intro hsub1
  exact ((gcd_reduced_bisected_sub_poisson_convex_inheritance Q₁ Q₂ (c := 2) (step' := 3) (g' := 1)
    hdisj hb (by linarith) (by norm_num) hQ1' hQ2' hne).2 hsub1).1

-- ============================================================================
-- SECTION 2: 3-PROGRESSION SPARSE-SAMPLING FORMULA & SELBERG SYMMETRY
-- ============================================================================

/-- **`R9.3` & `R9.4a`:** Exact 3-Progression Decomposition of `onePrimeStepKernel` AND
    All-Positive 4-Term Selberg Prime Factor Identity (for any prime `q ≥ 5` with `¬ q ∣ (2 * g)`):
    1. Disjointness of the 3 resonant classes `q ∣ d`, `q ∣ (step*d - g)`, `q ∣ (step*d + g)`;
    2. `q - ν(q; d) = (q - 4) + 2 * [q ∣ d] + [q ∣ step*d - g] + [q ∣ step*d + g]` (pure `ℕ` all-positive!);
    3. `w_q(d) = -4 + 2*q * [q ∣ d] + q * [q ∣ step*d - g] + q * [q ∣ step*d + g]`;
    4. Exact 3-progression sampling identity for `Δ_step(q; Q, L)`! -/
theorem one_prime_step_kernel_three_progression_and_selberg_factor
    {step g q : ℕ} (hq_pr : Nat.Prime q) (hq5 : 5 ≤ q)
    (hgap : ¬ (q ∣ g)) (hgap2 : ¬ (q ∣ (2 * g))) :
    (∀ d : ℕ,
      (q ∣ d → ¬ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∧
               ¬ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) ∧
      ¬ (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∧
         ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)))) ∧
    (∀ d : ℕ,
      q - twinAutocorrForbiddenCount step g q d =
        (q - 4) +
        (if q ∣ d then 2 else 0) +
        (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ) then 1 else 0) +
        (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ) then 1 else 0)) ∧
    (∀ d : ℕ,
      onePrimeStepKernel step g q d =
        -4 +
        (if q ∣ d then 2 * (q : ℤ) else 0) +
        (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ) then (q : ℤ) else 0) +
        (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ) then (q : ℤ) else 0)) ∧
    (∀ (L : ℕ) (A : ℕ → ℤ),
      (∑ d ∈ Finset.Ico 1 L, A d * onePrimeStepKernel step g q d) =
        (q : ℤ) *
          (2 * (∑ d ∈ (Finset.Ico 1 L).filter (fun d : ℕ => q ∣ d), A d) +
           (∑ d ∈ (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)), A d) +
           (∑ d ∈ (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)), A d)) -
        4 * (∑ d ∈ Finset.Ico 1 L, A d)) := by
  have _ := hq_pr
  have hdisj : ∀ d : ℕ,
      (q ∣ d → ¬ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∧
               ¬ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) ∧
      ¬ (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∧
         ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) := by
    intro d
    refine ⟨fun hqd => ⟨?_, ?_⟩, ?_⟩
    · intro hm
      have hsd : (q : ℤ) ∣ (step : ℤ) * (d : ℤ) := dvd_mul_of_dvd_right (by exact_mod_cast hqd) (step : ℤ)
      have hg_z : (q : ℤ) ∣ (g : ℤ) := by
        have : (g : ℤ) = (step : ℤ) * (d : ℤ) - ((step : ℤ) * (d : ℤ) - (g : ℤ)) := by ring
        rw [this]; exact dvd_sub hsd hm
      exact hgap (by exact_mod_cast hg_z)
    · intro hp
      have hsd : (q : ℤ) ∣ (step : ℤ) * (d : ℤ) := dvd_mul_of_dvd_right (by exact_mod_cast hqd) (step : ℤ)
      have hg_z : (q : ℤ) ∣ (g : ℤ) := by
        have : (g : ℤ) = ((step : ℤ) * (d : ℤ) + (g : ℤ)) - (step : ℤ) * (d : ℤ) := by ring
        rw [this]; exact dvd_sub hp hsd
      exact hgap (by exact_mod_cast hg_z)
    · rintro ⟨hm, hp⟩
      have h2g : (q : ℤ) ∣ ((2 * g : ℕ) : ℤ) := by
        have : ((2 * g : ℕ) : ℤ) = ((step : ℤ) * (d : ℤ) + (g : ℤ)) - ((step : ℤ) * (d : ℤ) - (g : ℤ)) := by
          push_cast; ring
        rw [this]; exact dvd_sub hp hm
      exact hgap2 (by exact_mod_cast h2g)
  have hsel : ∀ d : ℕ,
      q - twinAutocorrForbiddenCount step g q d =
        (q - 4) +
        (if q ∣ d then 2 else 0) +
        (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ) then 1 else 0) +
        (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ) then 1 else 0) := by
    intro d
    obtain ⟨h0, hmp⟩ := hdisj d
    unfold twinAutocorrForbiddenCount
    have hq2 := Nat.sub_add_cancel (show 2 ≤ q by linarith)
    have hq3 := Nat.sub_add_cancel (show 3 ≤ q by linarith)
    have hq4 := Nat.sub_add_cancel (show 4 ≤ q by linarith)
    by_cases hqd : q ∣ d
    · obtain ⟨hnm, hnp⟩ := h0 hqd
      simp only [eq_true hqd, eq_false hnm, eq_false hnp, ↓reduceIte]; linarith
    · by_cases hm : (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)
      · have hnp : ¬ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)) := fun hp => hmp ⟨hm, hp⟩
        simp only [eq_false hqd, eq_true hm, eq_false hnp, true_or, ↓reduceIte]; linarith
      · by_cases hp : (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)
        · simp only [eq_false hqd, eq_false hm, eq_true hp, or_true, ↓reduceIte]; linarith
        · simp only [eq_false hqd, eq_false hm, eq_false hp, or_self, ↓reduceIte]; linarith
  have hw_eq : ∀ d : ℕ,
      onePrimeStepKernel step g q d =
        -4 +
        (if q ∣ d then 2 * (q : ℤ) else 0) +
        (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ) then (q : ℤ) else 0) +
        (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ) then (q : ℤ) else 0) := by
    intro d
    unfold onePrimeStepKernel
    rw [hsel d]
    have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith)
    have hq4 : ((q - 4 : ℕ) : ℤ) = (q : ℤ) - 4 := Nat.cast_sub (by linarith)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, hq2, hq4]
    split_ifs <;> push_cast <;> ring
  refine ⟨hdisj, hsel, hw_eq, fun L A => ?_⟩
  have hpt : ∀ d ∈ Finset.Ico 1 L, A d * onePrimeStepKernel step g q d =
      -(4 * A d) +
      (if q ∣ d then (2 * (q : ℤ)) * A d else 0) +
      (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ) then (q : ℤ) * A d else 0) +
      (if (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ) then (q : ℤ) * A d else 0) := by
    intro d _; rw [hw_eq d]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **`R9.4b`:** Exact Periodicity & Even Reflection Symmetry of `twinAutocorrForbiddenCount`,
    `onePrimeStepKernel`, and `C_Q(d)`:
    1. `ν(q; d + k * q) = ν(q; d)` and `ν(q; k * q - d) = ν(q; d)` (for `d ≤ k * q`);
    2. `w_q(d + k * q) = w_q(d)` and `w_q(k * q - d) = w_q(d)` (for `d ≤ k * q`);
    3. `C_Q(d + P_Q) = C_Q(d)` and `C_Q(P_Q - d) = C_Q(d)` (for `d ≤ P_Q`)! -/
theorem autocorr_and_step_kernel_periodicity_and_even_symmetry
    (Q : Finset ℕ) {step g : ℕ} :
    (∀ q k d : ℕ,
      twinAutocorrForbiddenCount step g q (d + k * q) = twinAutocorrForbiddenCount step g q d ∧
      onePrimeStepKernel step g q (d + k * q) = onePrimeStepKernel step g q d) ∧
    (∀ q k d : ℕ, d ≤ k * q →
      twinAutocorrForbiddenCount step g q (k * q - d) = twinAutocorrForbiddenCount step g q d ∧
      onePrimeStepKernel step g q (k * q - d) = onePrimeStepKernel step g q d) ∧
    (let P := ∏ q ∈ Q, q
     (∀ d : ℕ,
       (∏ q ∈ Q, (q - twinAutocorrForbiddenCount step g q (d + P))) =
         ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step g q d)) ∧
     (∀ d : ℕ, d ≤ P →
       (∏ q ∈ Q, (q - twinAutocorrForbiddenCount step g q (P - d))) =
         ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step g q d))) := by
  have hper_nu : ∀ q k d : ℕ,
      twinAutocorrForbiddenCount step g q (d + k * q) = twinAutocorrForbiddenCount step g q d := by
    intro q k d
    unfold twinAutocorrForbiddenCount
    have h0 : (q ∣ (d + k * q)) ↔ (q ∣ d) := by
      rw [Nat.dvd_add_left (dvd_mul_left q k)]
    have hm : ((q : ℤ) ∣ (step : ℤ) * ((d + k * q : ℕ) : ℤ) - (g : ℤ)) ↔
        ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) := by
      have hrew : (step : ℤ) * ((d + k * q : ℕ) : ℤ) - (g : ℤ) =
          ((step : ℤ) * (d : ℤ) - (g : ℤ)) + (q : ℤ) * ((step : ℤ) * (k : ℤ)) := by push_cast; ring
      rw [hrew, dvd_add_left (dvd_mul_right (q : ℤ) _)]
    have hp : ((q : ℤ) ∣ (step : ℤ) * ((d + k * q : ℕ) : ℤ) + (g : ℤ)) ↔
        ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)) := by
      have hrew : (step : ℤ) * ((d + k * q : ℕ) : ℤ) + (g : ℤ) =
          ((step : ℤ) * (d : ℤ) + (g : ℤ)) + (q : ℤ) * ((step : ℤ) * (k : ℤ)) := by push_cast; ring
      rw [hrew, dvd_add_left (dvd_mul_right (q : ℤ) _)]
    simp only [h0, hm, hp]
  have heven_nu : ∀ q k d : ℕ, d ≤ k * q →
      twinAutocorrForbiddenCount step g q (k * q - d) = twinAutocorrForbiddenCount step g q d := by
    intro q k d hle
    unfold twinAutocorrForbiddenCount
    have hsub_z : ((k * q - d : ℕ) : ℤ) = (k : ℤ) * (q : ℤ) - (d : ℤ) := by
      rw [Nat.cast_sub hle]; push_cast; rfl
    have h0 : (q ∣ (k * q - d)) ↔ (q ∣ d) := by
      have h1 : (q ∣ (k * q - d)) ↔ ((q : ℤ) ∣ ((k * q - d : ℕ) : ℤ)) :=
        ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
      have h2 : (q ∣ d) ↔ ((q : ℤ) ∣ (d : ℤ)) :=
        ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
      rw [h1, h2, hsub_z]
      have hkq : (q : ℤ) ∣ (k : ℤ) * (q : ℤ) := dvd_mul_left (q : ℤ) (k : ℤ)
      constructor
      · intro h
        have : (d : ℤ) = (k : ℤ) * (q : ℤ) - ((k : ℤ) * (q : ℤ) - (d : ℤ)) := by ring
        rw [this]; exact dvd_sub hkq h
      · intro h; exact dvd_sub hkq h
    have hm_to_p : ((q : ℤ) ∣ (step : ℤ) * ((k * q - d : ℕ) : ℤ) - (g : ℤ)) ↔
        ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)) := by
      rw [hsub_z]
      have hrew : (step : ℤ) * ((k : ℤ) * (q : ℤ) - (d : ℤ)) - (g : ℤ) =
          (q : ℤ) * ((step : ℤ) * (k : ℤ)) - ((step : ℤ) * (d : ℤ) + (g : ℤ)) := by ring
      rw [hrew]
      have hkq : (q : ℤ) ∣ (q : ℤ) * ((step : ℤ) * (k : ℤ)) := dvd_mul_right (q : ℤ) _
      constructor
      · intro h
        have : (step : ℤ) * (d : ℤ) + (g : ℤ) =
            (q : ℤ) * ((step : ℤ) * (k : ℤ)) - ((q : ℤ) * ((step : ℤ) * (k : ℤ)) - ((step : ℤ) * (d : ℤ) + (g : ℤ))) := by ring
        rw [this]; exact dvd_sub hkq h
      · intro h; exact dvd_sub hkq h
    have hp_to_m : ((q : ℤ) ∣ (step : ℤ) * ((k * q - d : ℕ) : ℤ) + (g : ℤ)) ↔
        ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) := by
      rw [hsub_z]
      have hrew : (step : ℤ) * ((k : ℤ) * (q : ℤ) - (d : ℤ)) + (g : ℤ) =
          (q : ℤ) * ((step : ℤ) * (k : ℤ)) - ((step : ℤ) * (d : ℤ) - (g : ℤ)) := by ring
      rw [hrew]
      have hkq : (q : ℤ) ∣ (q : ℤ) * ((step : ℤ) * (k : ℤ)) := dvd_mul_right (q : ℤ) _
      constructor
      · intro h
        have : (step : ℤ) * (d : ℤ) - (g : ℤ) =
            (q : ℤ) * ((step : ℤ) * (k : ℤ)) - ((q : ℤ) * ((step : ℤ) * (k : ℤ)) - ((step : ℤ) * (d : ℤ) - (g : ℤ))) := by ring
        rw [this]; exact dvd_sub hkq h
      · intro h; exact dvd_sub hkq h
    have hor : (((q : ℤ) ∣ (step : ℤ) * ((k * q - d : ℕ) : ℤ) - (g : ℤ)) ∨
                ((q : ℤ) ∣ (step : ℤ) * ((k * q - d : ℕ) : ℤ) + (g : ℤ))) ↔
               (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∨
                ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) := by
      rw [hm_to_p, hp_to_m, or_comm]
    simp only [h0, hor]
  refine ⟨fun q k d => ⟨hper_nu q k d, by unfold onePrimeStepKernel; rw [hper_nu q k d]⟩,
    fun q k d hle => ⟨heven_nu q k d hle, by unfold onePrimeStepKernel; rw [heven_nu q k d hle]⟩,
    ?_, ?_⟩
  · intro d
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x : ℕ => x) hq
    rw [hm, mul_comm q m, hper_nu q m d]
  · intro d hle
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x : ℕ => x) hq
    rw [hm, mul_comm q m] at hle ⊢
    rw [heven_nu q m d hle]

-- ============================================================================
-- SECTION 3: EXACT SINGLE-PRIME FEJÉR KERNEL & UNIVERSAL SUB-BINOMIAL LAW
-- ============================================================================

/-- **`R9.2a`:** Exact Single-Prime Fejér Kernel Law & Universal Quadratic-Discriminant Theorem:
    1. Exact bridge: `Var(L; {q}) = 2 * q * L * (q - 2) + 2 * q * F_q(L)`;
    2. **Universal Large-`L` Negative Drift (`∀ L ≥ q`, even adjacent hits!):**
       `2 * F_q(L) ≤ q^2 - 2 * L * (q - 2) < 0`;
    3. **Universal All-`L` Non-Positivity & Strict Sub-Binomial Law:**
       whenever `1 ≤ d_cyc`, `2 * d_cyc ≤ q`, `(q + 2)^2 ≤ 8 * q * d_cyc`, and
       `∀ d ∈ Ico 1 d_cyc, ¬ (q ∣ step*d - g) ∧ ¬ (q ∣ step*d + g)`:
       `F_q(L) ≤ 0` AND `Var(L; {q}) ≤ 2 * q * L * (q - 2)` FOR EVERY `L ∈ ℕ`! -/
theorem single_prime_fejer_kernel_exact_and_sub_binomial_law
    {q step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hgap2 : ¬ (q ∣ (2 * (b₂ - b₁)))) :
    let g := b₂ - b₁
    windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) =
      2 * (q : ℤ) * (L : ℤ) * ((q - 2 : ℕ) : ℤ) + 2 * (q : ℤ) * singlePrimeFejerKernel step g q L ∧
    (q ≤ L →
      2 * singlePrimeFejerKernel step g q L ≤ (q : ℤ) ^ 2 - 2 * (L : ℤ) * ((q - 2 : ℕ) : ℤ) ∧
      singlePrimeFejerKernel step g q L < 0) ∧
    (∀ d_cyc : ℕ, 1 ≤ d_cyc → 2 * d_cyc ≤ q → (q + 2) ^ 2 ≤ 8 * q * d_cyc →
      (∀ d ∈ Finset.Ico 1 d_cyc,
        ¬ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∧
        ¬ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) →
      singlePrimeFejerKernel step g q L ≤ 0 ∧
      windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) ≤
        2 * (q : ℤ) * (L : ℤ) * ((q - 2 : ℕ) : ℤ)) := by
  dsimp only
  set g := b₂ - b₁
  have hQ0 : ∀ r ∈ (∅ : Finset ℕ), Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ g) :=
    fun _ hr => False.elim (Finset.notMem_empty _ hr)
  have hstep := (one_prime_variance_step_recurrence_and_zero_mean_kernel (∅ : Finset ℕ) (L := L)
    (Finset.notMem_empty q) hb hQ0 hq).2.1
  have hvar0 : windowClippingVarianceInt 1 L (harmonicBothOpenInd ∅ step b₁ b₂) = 0 := by
    unfold windowClippingVarianceInt periodicTotal slidingWindowCount harmonicBothOpenInd
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    ring
  have hbridge : windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) =
      2 * (q : ℤ) * (L : ℤ) * ((q - 2 : ℕ) : ℤ) + 2 * (q : ℤ) * singlePrimeFejerKernel step g q L := by
    have hsing : insert q (∅ : Finset ℕ) = {q} := rfl
    rw [hsing] at hstep
    simp only [Finset.prod_empty, Finset.prod_singleton, Nat.cast_one, one_pow, mul_one] at hstep
    rw [hvar0, mul_zero, zero_add] at hstep
    exact hstep
  have hlarge : q ≤ L →
      2 * singlePrimeFejerKernel step g q L ≤ (q : ℤ) ^ 2 - 2 * (L : ℤ) * ((q - 2 : ℕ) : ℤ) ∧
      singlePrimeFejerKernel step g q L < 0 := by
    intro hqL
    have hQ1 : ∀ r ∈ ({q} : Finset ℕ), Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ g) := by
      intro r hr; rw [Finset.mem_singleton.mp hr]; exact hq
    have hparseval := (exact_pure_int_parseval_window_variance_decomposition {q} (L := L) hb hQ1).1
    have hpow : ({q} : Finset ℕ).powerset.erase ∅ = {{q}} := by
      ext D; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_singleton,
        Finset.subset_singleton_iff]
      constructor
      · rintro ⟨hne, rfl | rfl⟩; exact False.elim (hne rfl); rfl
      · rintro rfl; exact ⟨Finset.singleton_ne_empty q, Or.inr rfl⟩
    have hP1 : (∏ r ∈ ({q} : Finset ℕ), r) = q := Finset.prod_singleton _ _
    rw [hP1, hpow, Finset.sum_singleton] at hparseval
    have hw1 : modeComplementWeight {q} {q} = 1 := by
      unfold modeComplementWeight; rw [Finset.sdiff_self, Finset.prod_empty]
    rw [hw1, one_pow, one_mul] at hparseval
    have hub := (single_prime_parseval_mode_energy_universal_bound {q} (L := L) hb hQ1).1 q
      (Finset.mem_singleton_self q)
    dsimp only at hub
    rw [hP1, Finset.sdiff_self, Finset.prod_empty, one_mul] at hub
    have hvar_q3 : windowClippingVarianceInt q L (harmonicBothOpenInd {q} step b₁ b₂) ≤ (q : ℤ) ^ 3 := by
      rw [hparseval, hub.1]; exact le_trans hub.2.1 hub.2.2
    rw [hbridge] at hvar_q3
    have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.1.pos
    have hbd : 2 * singlePrimeFejerKernel step g q L ≤ (q : ℤ) ^ 2 - 2 * (L : ℤ) * ((q - 2 : ℕ) : ℤ) := by
      have h1 : (0 : ℤ) ≤ (q : ℤ) * ((q : ℤ) ^ 2 - 2 * (L : ℤ) * ((q - 2 : ℕ) : ℤ) -
          2 * singlePrimeFejerKernel step g q L) := by linarith
      have h2 := nonneg_of_mul_nonneg_right h1 hq_pos
      linarith
    have hq5_z : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.2.1
    have hqL_z : (q : ℤ) ≤ (L : ℤ) := by exact_mod_cast hqL
    have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith [hq.2.1])
    have hneg : singlePrimeFejerKernel step g q L < 0 := by rw [hq2_z] at hbd; nlinarith
    exact ⟨hbd, hneg⟩
  refine ⟨hbridge, hlarge, fun d_cyc hd1 h2d hdisc hno_small => ?_⟩
  have hF_le0 : singlePrimeFejerKernel step g q L ≤ 0 := by
    rcases le_or_gt q L with hqL | hLq
    · exact le_of_lt (hlarge hqL).2
    · -- Case L < q: use R9.3 3-progression sampling formula!
      have h3p := (one_prime_step_kernel_three_progression_and_selberg_factor (step := step)
        hq.1 hq.2.1 hq.2.2.2 hgap2).2.2.2 L (fun d => ((L - d : ℕ) : ℤ))
      change singlePrimeFejerKernel step g q L = _ at h3p
      rw [h3p]
      -- Zero multiples of q in Ico 1 L since L < q
      have hfilt0 : (Finset.Ico 1 L).filter (fun d => q ∣ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd hqd
        obtain ⟨hd1', hdL⟩ := Finset.mem_Ico.mp hd
        linarith [Nat.le_of_dvd (by linarith) hqd]
      -- Uniqueness modulo q: at most 1 element in Ico 1 L satisfies q ∣ (step * d - g), and at most 1 satisfies +g!
      have huniq_minus : ∀ d1 d2 : ℕ, d1 ∈ Finset.Ico 1 L → d2 ∈ Finset.Ico 1 L →
          ((q : ℤ) ∣ (step : ℤ) * (d1 : ℤ) - (g : ℤ)) →
          ((q : ℤ) ∣ (step : ℤ) * (d2 : ℤ) - (g : ℤ)) → d1 = d2 := by
        intro d1 d2 h1 h2 hm1 hm2
        have hlt1 : d1 < q := lt_trans (Finset.mem_Ico.mp h1).2 hLq
        have hlt2 : d2 < q := lt_trans (Finset.mem_Ico.mp h2).2 hLq
        have hle_eq : ∀ u v : ℕ, u ≤ v → v < q →
            ((q : ℤ) ∣ (step : ℤ) * (u : ℤ) - (g : ℤ)) →
            ((q : ℤ) ∣ (step : ℤ) * (v : ℤ) - (g : ℤ)) → u = v := by
          intro u v huv hvq hu hv
          have hsub : (q : ℤ) ∣ ((step * (v - u) : ℕ) : ℤ) := by
            have hrew : ((step * (v - u) : ℕ) : ℤ) =
                ((step : ℤ) * (v : ℤ) - (g : ℤ)) - ((step : ℤ) * (u : ℤ) - (g : ℤ)) := by
              rw [Nat.cast_mul, Nat.cast_sub huv]; ring
            rw [hrew]; exact dvd_sub hv hu
          have hnat : q ∣ step * (v - u) := by exact_mod_cast hsub
          have hd_vu : q ∣ v - u := hq.2.2.1.symm.dvd_of_dvd_mul_left hnat
          have hlt_vu : v - u < q := lt_of_le_of_lt (Nat.sub_le v u) hvq
          have hz : v - u = 0 := by
            rcases eq_or_lt_of_le (Nat.zero_le (v - u)) with h | hpos
            · exact h.symm
            · exfalso; linarith [Nat.le_of_dvd hpos hd_vu]
          linarith [Nat.sub_add_cancel huv]
        rcases le_total d1 d2 with hle | hge
        · exact hle_eq d1 d2 hle hlt2 hm1 hm2
        · exact (hle_eq d2 d1 hge hlt1 hm2 hm1).symm
      have huniq_plus : ∀ d1 d2 : ℕ, d1 ∈ Finset.Ico 1 L → d2 ∈ Finset.Ico 1 L →
          ((q : ℤ) ∣ (step : ℤ) * (d1 : ℤ) + (g : ℤ)) →
          ((q : ℤ) ∣ (step : ℤ) * (d2 : ℤ) + (g : ℤ)) → d1 = d2 := by
        intro d1 d2 h1 h2 hp1 hp2
        have hlt1 : d1 < q := lt_trans (Finset.mem_Ico.mp h1).2 hLq
        have hlt2 : d2 < q := lt_trans (Finset.mem_Ico.mp h2).2 hLq
        have hle_eq : ∀ u v : ℕ, u ≤ v → v < q →
            ((q : ℤ) ∣ (step : ℤ) * (u : ℤ) + (g : ℤ)) →
            ((q : ℤ) ∣ (step : ℤ) * (v : ℤ) + (g : ℤ)) → u = v := by
          intro u v huv hvq hu hv
          have hsub : (q : ℤ) ∣ ((step * (v - u) : ℕ) : ℤ) := by
            have hrew : ((step * (v - u) : ℕ) : ℤ) =
                ((step : ℤ) * (v : ℤ) + (g : ℤ)) - ((step : ℤ) * (u : ℤ) + (g : ℤ)) := by
              rw [Nat.cast_mul, Nat.cast_sub huv]; ring
            rw [hrew]; exact dvd_sub hv hu
          have hnat : q ∣ step * (v - u) := by exact_mod_cast hsub
          have hd_vu : q ∣ v - u := hq.2.2.1.symm.dvd_of_dvd_mul_left hnat
          have hlt_vu : v - u < q := lt_of_le_of_lt (Nat.sub_le v u) hvq
          have hz : v - u = 0 := by
            rcases eq_or_lt_of_le (Nat.zero_le (v - u)) with h | hpos
            · exact h.symm
            · exfalso; linarith [Nat.le_of_dvd hpos hd_vu]
          linarith [Nat.sub_add_cancel huv]
        rcases le_total d1 d2 with hle | hge
        · exact hle_eq d1 d2 hle hlt2 hp1 hp2
        · exact (hle_eq d2 d1 hge hlt1 hp2 hp1).symm
      -- Moreover, if BOTH a minus-root dm and a plus-root dp lie in Ico 1 L, then dm + dp = q!
      have hpair_sum_q : ∀ dm dp : ℕ, dm ∈ Finset.Ico 1 L → dp ∈ Finset.Ico 1 L →
          ((q : ℤ) ∣ (step : ℤ) * (dm : ℤ) - (g : ℤ)) →
          ((q : ℤ) ∣ (step : ℤ) * (dp : ℤ) + (g : ℤ)) → dm + dp = q := by
        intro dm dp hm_mem hp_mem hdm hdp
        have hsum_z : (q : ℤ) ∣ ((step * (dm + dp) : ℕ) : ℤ) := by
          have hrew : ((step * (dm + dp) : ℕ) : ℤ) =
              ((step : ℤ) * (dm : ℤ) - (g : ℤ)) + ((step : ℤ) * (dp : ℤ) + (g : ℤ)) := by
            push_cast; ring
          rw [hrew]; exact dvd_add hdm hdp
        have hnat : q ∣ step * (dm + dp) := by exact_mod_cast hsum_z
        have hd_sum : q ∣ dm + dp := hq.2.2.1.symm.dvd_of_dvd_mul_left hnat
        obtain ⟨k, hk⟩ := hd_sum
        have hpos : 0 < dm + dp := by linarith [(Finset.mem_Ico.mp hm_mem).1]
        have hlt2q : dm + dp < 2 * q := by
          linarith [(Finset.mem_Ico.mp hm_mem).2, (Finset.mem_Ico.mp hp_mem).2]
        have hk1 : k = 1 := by
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
          · simp at hk; linarith
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with rfl | hk_gt1
            · rfl
            · exfalso; have : 2 * q ≤ q * k := by nlinarith
              linarith
        rw [hk, hk1, mul_one]
      have htri : 4 * (∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℤ)) = 2 * (L : ℤ) * ((L : ℤ) - 1) := by
        have hnat := two_mul_sum_Ico_sub L
        have hz : ((2 * ∑ d ∈ Finset.Ico 1 L, (L - d) : ℕ) : ℤ) = ((L * (L - 1) : ℕ) : ℤ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hz
        cases L with
        | zero => simp
        | succ k =>
          rw [Nat.add_sub_cancel k 1] at hz
          push_cast at hz ⊢; linarith
      set Sm := (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ))
      set Sp := (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))
      rw [hfilt0, Finset.sum_empty, mul_zero, zero_add, htri]
      have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      have hdisc_z : ((q : ℤ) + 2) ^ 2 ≤ 8 * (q : ℤ) * (d_cyc : ℤ) := by
        have hz : (((q + 2) ^ 2 : ℕ) : ℤ) ≤ ((8 * q * d_cyc : ℕ) : ℤ) := by exact_mod_cast hdisc
        push_cast at hz; exact hz
      by_cases hSm : Sm.Nonempty
      · obtain ⟨dm, hdm_mem⟩ := hSm
        have hSm_eq : Sm = {dm} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hdm_mem, fun d hd => huniq_minus d dm (Finset.mem_filter.mp hd).1
            (Finset.mem_filter.mp hdm_mem).1 (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp hdm_mem).2⟩
        have hdm_ico := (Finset.mem_filter.mp hdm_mem).1
        have hdm_ge : d_cyc ≤ dm := by
          by_contra hlt; push Not at hlt
          exact (hno_small dm (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hdm_ico).1, hlt⟩)).1
            (Finset.mem_filter.mp hdm_mem).2
        by_cases hSp : Sp.Nonempty
        · obtain ⟨dp, hdp_mem⟩ := hSp
          have hSp_eq : Sp = {dp} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hdp_mem, fun d hd => huniq_plus d dp (Finset.mem_filter.mp hd).1
              (Finset.mem_filter.mp hdp_mem).1 (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp hdp_mem).2⟩
          have hdp_ico := (Finset.mem_filter.mp hdp_mem).1
          have hsum_q := hpair_sum_q dm dp hdm_ico hdp_ico
            (Finset.mem_filter.mp hdm_mem).2 (Finset.mem_filter.mp hdp_mem).2
          rw [hSm_eq, hSp_eq, Finset.sum_singleton, Finset.sum_singleton]
          have hm_sub : ((L - dm : ℕ) : ℤ) = (L : ℤ) - (dm : ℤ) :=
            Nat.cast_sub (le_of_lt (Finset.mem_Ico.mp hdm_ico).2)
          have hp_sub : ((L - dp : ℕ) : ℤ) = (L : ℤ) - (dp : ℤ) :=
            Nat.cast_sub (le_of_lt (Finset.mem_Ico.mp hdp_ico).2)
          rw [hm_sub, hp_sub]
          have hsum_qz : (dm : ℤ) + (dp : ℤ) = (q : ℤ) := by exact_mod_cast hsum_q
          have hL2 : (2 : ℤ) ≤ (L : ℤ) := by
            have : 2 ≤ L := by
              have h1 := (Finset.mem_Ico.mp hdm_ico).1
              have h2 := (Finset.mem_Ico.mp hdp_ico).1
              have h3 := (Finset.mem_Ico.mp hdm_ico).2
              have h4 := (Finset.mem_Ico.mp hdp_ico).2
              linarith [hq.2.1]
            exact_mod_cast this
          have hid : (q : ℤ) * (((L : ℤ) - (dm : ℤ)) + ((L : ℤ) - (dp : ℤ))) - 2 * (L : ℤ) * ((L : ℤ) - 1) =
              -(((q : ℤ) - (L : ℤ)) ^ 2 + (L : ℤ) * ((L : ℤ) - 2)) := by
            linear_combination -(q : ℤ) * hsum_qz
          rw [hid]
          have hsq : (0 : ℤ) ≤ ((q : ℤ) - (L : ℤ)) ^ 2 := sq_nonneg _
          have hL_nn : (0 : ℤ) ≤ (L : ℤ) * ((L : ℤ) - 2) := mul_nonneg (by linarith) (by linarith)
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hSp, hSm_eq, Finset.sum_singleton, Finset.sum_empty, add_zero]
          have hm_sub : ((L - dm : ℕ) : ℤ) = (L : ℤ) - (dm : ℤ) :=
            Nat.cast_sub (le_of_lt (Finset.mem_Ico.mp hdm_ico).2)
          rw [hm_sub]
          have hdm_ge_z : (d_cyc : ℤ) ≤ (dm : ℤ) := by exact_mod_cast hdm_ge
          have hquad : 8 * (2 * (L : ℤ) * ((L : ℤ) - 1) - (q : ℤ) * ((L : ℤ) - (d_cyc : ℤ))) =
              (4 * (L : ℤ) - ((q : ℤ) + 2)) ^ 2 + (8 * (q : ℤ) * (d_cyc : ℤ) - ((q : ℤ) + 2) ^ 2) := by ring
          have hsq : (0 : ℤ) ≤ (4 * (L : ℤ) - ((q : ℤ) + 2)) ^ 2 := sq_nonneg _
          have hle_q : (q : ℤ) * ((L : ℤ) - (dm : ℤ)) ≤ (q : ℤ) * ((L : ℤ) - (d_cyc : ℤ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hq_nn
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSm, Finset.sum_empty, zero_add]
        by_cases hSp : Sp.Nonempty
        · obtain ⟨dp, hdp_mem⟩ := hSp
          have hSp_eq : Sp = {dp} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hdp_mem, fun d hd => huniq_plus d dp (Finset.mem_filter.mp hd).1
              (Finset.mem_filter.mp hdp_mem).1 (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp hdp_mem).2⟩
          have hdp_ico := (Finset.mem_filter.mp hdp_mem).1
          have hdp_ge : d_cyc ≤ dp := by
            by_contra hlt; push Not at hlt
            exact (hno_small dp (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hdp_ico).1, hlt⟩)).2
              (Finset.mem_filter.mp hdp_mem).2
          rw [hSp_eq, Finset.sum_singleton]
          have hp_sub : ((L - dp : ℕ) : ℤ) = (L : ℤ) - (dp : ℤ) :=
            Nat.cast_sub (le_of_lt (Finset.mem_Ico.mp hdp_ico).2)
          rw [hp_sub]
          have hdp_ge_z : (d_cyc : ℤ) ≤ (dp : ℤ) := by exact_mod_cast hdp_ge
          have hquad : 8 * (2 * (L : ℤ) * ((L : ℤ) - 1) - (q : ℤ) * ((L : ℤ) - (d_cyc : ℤ))) =
              (4 * (L : ℤ) - ((q : ℤ) + 2)) ^ 2 + (8 * (q : ℤ) * (d_cyc : ℤ) - ((q : ℤ) + 2) ^ 2) := by ring
          have hsq : (0 : ℤ) ≤ (4 * (L : ℤ) - ((q : ℤ) + 2)) ^ 2 := sq_nonneg _
          have hle_q : (q : ℤ) * ((L : ℤ) - (dp : ℤ)) ≤ (q : ℤ) * ((L : ℤ) - (d_cyc : ℤ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hq_nn
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hSp, Finset.sum_empty, mul_zero, zero_sub]
          cases L with
          | zero => simp
          | succ k =>
            have hk : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
            have hprod : (0 : ℤ) ≤ ((k : ℤ) + 1) * (k : ℤ) := mul_nonneg (by linarith) hk
            push_cast; linarith
  refine ⟨hF_le0, ?_⟩
  rw [hbridge]
  have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
  have hprod : 2 * (q : ℤ) * singlePrimeFejerKernel step g q L ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hF_le0
  linarith

/-- **`R9.2b`:** Unconditional Twin-Prime (`6k ± 1`) Single-Prime Fejér Non-Positivity & Strict
    Sub-Binomial Variance Law: for EVERY prime `q ≥ 5` and EVERY `L ∈ ℕ`:
    1. `F_q(L) = ∑_{1 ≤ d < L} (L - d) * w_q(d) ≤ 0`;
    2. `Var(L; {q}) ≤ 2 * q * L * (q - 2)` (`Fano(L; {q}) ≤ 1 - δ_q < 1`)! -/
theorem twin_6k_single_prime_fejer_nonpos_and_sub_binomial_all_L
    {q b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂) (hg : b₂ - b₁ = 2) (hq_pr : Nat.Prime q) (hq5 : 5 ≤ q) :
    singlePrimeFejerKernel 6 2 q L ≤ 0 ∧
    windowClippingVarianceInt q L (harmonicBothOpenInd {q} 6 b₁ b₂) ≤
      2 * (q : ℤ) * (L : ℤ) * ((q - 2 : ℕ) : ℤ) := by
  have hcop2 : Nat.Coprime 2 q :=
    (hq_pr.coprime_iff_not_dvd.mpr fun h => by linarith [Nat.le_of_dvd (by norm_num) h]).symm
  have hcop3 : Nat.Coprime 3 q :=
    (hq_pr.coprime_iff_not_dvd.mpr fun h => by linarith [Nat.le_of_dvd (by norm_num) h]).symm
  have hcop6 : Nat.Coprime 6 q := by
    have : 6 = 2 * 3 := by norm_num
    rw [this]; exact Nat.Coprime.mul_left hcop2 hcop3
  have hnd2 : ¬ (q ∣ (b₂ - b₁)) := fun h => by rw [hg] at h; linarith [Nat.le_of_dvd (by norm_num) h]
  have hnd4 : ¬ (q ∣ (2 * (b₂ - b₁))) := fun h => by rw [hg] at h; linarith [Nat.le_of_dvd (by norm_num) h]
  set d_cyc := (q + 1) / 3
  have h3d_ge : q - 1 ≤ 3 * d_cyc := by
    have hdiv := Nat.div_add_mod (q + 1) 3
    have hmod_lt : (q + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hq1 := Nat.sub_add_cancel (show 1 ≤ q by linarith)
    dsimp only [d_cyc]; linarith
  have h3d_le : 3 * d_cyc ≤ q + 1 := Nat.mul_div_le (q + 1) 3
  have hd1 : 1 ≤ d_cyc := by
    have hq1 := Nat.sub_add_cancel (show 1 ≤ q by linarith)
    linarith
  have h2d : 2 * d_cyc ≤ q := by linarith
  have hdisc : (q + 2) ^ 2 ≤ 8 * q * d_cyc := by
    have hq1_add : q - 1 + 1 = q := Nat.sub_add_cancel (show 1 ≤ q by linarith)
    have hmul : 3 * (q + 2) ^ 2 ≤ 3 * (8 * q * d_cyc) := by
      have h1 : 8 * q * (q - 1) ≤ 8 * q * (3 * d_cyc) := Nat.mul_le_mul_left (8 * q) h3d_ge
      nlinarith
    linarith
  have hno_small : ∀ d ∈ Finset.Ico 1 d_cyc,
      ¬ ((q : ℤ) ∣ (6 : ℤ) * (d : ℤ) - ((b₂ - b₁ : ℕ) : ℤ)) ∧
      ¬ ((q : ℤ) ∣ (6 : ℤ) * (d : ℤ) + ((b₂ - b₁ : ℕ) : ℤ)) := by
    intro d hd
    obtain ⟨hd1', hd_lt⟩ := Finset.mem_Ico.mp hd
    have h3d_bound : 3 * d + 1 < q := by
      -- Since q is prime ≥ 5, ¬ (3 ∣ q), so (q + 1) % 3 ∈ {0, 2}:
      -- if q = 3m + 1 then d_cyc = m and 3d + 1 ≤ 3(m-1) + 1 = q - 3 < q;
      -- if q = 3m + 2 then d_cyc = m + 1 and 3d + 1 ≤ 3m + 1 = q - 1 < q!
      have hdiv := Nat.div_add_mod (q + 1) 3
      have hnd3 : ¬ (3 ∣ q) := fun h => by
        rcases hq_pr.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> linarith
      have hmod_ne1 : (q + 1) % 3 ≠ 1 := by
        intro h1
        rw [h1] at hdiv
        exact hnd3 ⟨(q + 1) / 3, by linarith⟩
      have hmod_lt : (q + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have h3dm1 : 3 * (d_cyc - 1) + 1 < q := by
        have hsub := Nat.sub_add_cancel hd1
        dsimp only [d_cyc] at hsub ⊢
        rcases eq_or_lt_of_le (Nat.zero_le ((q + 1) % 3)) with hz | hpos
        · rw [← hz] at hdiv; linarith
        · have h2 : (q + 1) % 3 = 2 := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
            · exact False.elim (hmod_ne1 h1.symm)
            · linarith
          rw [h2] at hdiv; linarith
      have hd_le : d ≤ d_cyc - 1 := by
        have hsub := Nat.sub_add_cancel hd1
        linarith
      linarith
    rw [hg]
    constructor
    · intro hm
      have hrew : (6 : ℤ) * (d : ℤ) - ((2 : ℕ) : ℤ) = ((2 * (3 * d - 1) : ℕ) : ℤ) := by
        have h1 := Nat.sub_add_cancel (show 1 ≤ 3 * d by linarith)
        have hsub : ((3 * d - 1 : ℕ) : ℤ) = 3 * (d : ℤ) - 1 := by
          rw [Nat.cast_sub (by linarith)]; push_cast; rfl
        rw [Nat.cast_mul, hsub]; push_cast; ring
      rw [hrew] at hm
      have hnat : q ∣ 2 * (3 * d - 1) := by exact_mod_cast hm
      have hdiv : q ∣ 3 * d - 1 := hcop2.symm.dvd_of_dvd_mul_left hnat
      have hpos : 0 < 3 * d - 1 := by linarith [Nat.sub_add_cancel (show 1 ≤ 3 * d by linarith)]
      linarith [Nat.le_of_dvd hpos hdiv, Nat.sub_le (3 * d) 1]
    · intro hp
      have hrew : (6 : ℤ) * (d : ℤ) + ((2 : ℕ) : ℤ) = ((2 * (3 * d + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hrew] at hp
      have hnat : q ∣ 2 * (3 * d + 1) := by exact_mod_cast hp
      have hdiv : q ∣ 3 * d + 1 := hcop2.symm.dvd_of_dvd_mul_left hnat
      linarith [Nat.le_of_dvd (by linarith) hdiv]
  have hmain := (single_prime_fejer_kernel_exact_and_sub_binomial_law (L := L) hb
    ⟨hq_pr, hq5, hcop6, hnd2⟩ hnd4).2.2 d_cyc hd1 h2d hdisc hno_small
  rw [hg] at hmain
  exact hmain

-- ============================================================================
-- SECTION 4: MIRROR-PAIR EXACT PERIODICITY & DIAGONAL NEGATIVE LINEAR DRIFT
-- ============================================================================

/-- **`R9.5a`:** Exact Residue-Class Zero Mean (`mod M`) & Exact Mirror-Pair Periodicity (`Ψ_q(L + qM) = Ψ_q(L)`):
    1. Every residue class `α < M` (`Coprime q M`) has exact zero kernel sum over `[0, q * M)`;
    2. Every off-diagonal mirror pair `(α, M - α)` (`0 < α < M`) has exact zero first moment
       `∑_{S(α)} d * w_q(d) + ∑_{S(M - α)} d * w_q(d) = 0`;
    3. Every off-diagonal mirror pair is **STRICTLY PERIODIC IN `L` WITH ZERO LINEAR DRIFT**:
       `mirrorPairFejerSum step g q M α (L + q * M) = mirrorPairFejerSum step g q M α L`! -/
theorem step_kernel_zero_mean_mod_M_and_mirror_periodicity
    {q M step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (hM : 1 ≤ M) (hcop_qM : Nat.Coprime q M)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let g := b₂ - b₁
    (∀ α : ℕ, α < M →
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        onePrimeStepKernel step g q d) = 0) ∧
    (∀ α : ℕ, 0 < α → α < M →
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        (d : ℤ) * onePrimeStepKernel step g q d) +
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = M - α),
        (d : ℤ) * onePrimeStepKernel step g q d) = 0) ∧
    (∀ α L : ℕ, 0 < α → α < M →
      mirrorPairFejerSum step g q M α (L + q * M) = mirrorPairFejerSum step g q M α L) := by
  dsimp only
  set g := b₂ - b₁
  have hM_pos : 0 < M := hM
  have hqM_pos : 0 < q * M := Nat.mul_pos hq.1.pos hM_pos
  have hzero_w : (∑ d ∈ Finset.range q, onePrimeStepKernel step g q d) = 0 := by
    have hQ0 : ∀ r ∈ (∅ : Finset ℕ), Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ g) :=
      fun _ hr => False.elim (Finset.notMem_empty _ hr)
    exact (one_prime_variance_step_recurrence_and_zero_mean_kernel ∅ (L := 1)
      (Finset.notMem_empty q) hb hQ0 hq).1
  have hper_w : ∀ k d : ℕ, onePrimeStepKernel step g q (d + k * q) = onePrimeStepKernel step g q d :=
    fun k d => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).1 q k d).2
  have heven_w : ∀ k d : ℕ, d ≤ k * q →
      onePrimeStepKernel step g q (k * q - d) = onePrimeStepKernel step g q d :=
    fun k d hle => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).2.1 q k d hle).2
  have hmod_w : ∀ d : ℕ, onePrimeStepKernel step g q d = onePrimeStepKernel step g q (d % q) := by
    intro d
    have hdiv := Nat.div_add_mod d q
    have hrew : d = d % q + (d / q) * q := by linarith
    conv_lhs => rw [hrew]
    exact hper_w (d / q) (d % q)
  -- 1. Zero-mean on every residue class α < M over range (q * M) via CRT bijection d ↦ d % q!
  have hzero_modM : ∀ α : ℕ, α < M →
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        onePrimeStepKernel step g q d) = 0 := by
    intro α hα
    have hbij : (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        onePrimeStepKernel step g q d) =
        ∑ r ∈ Finset.range q, onePrimeStepKernel step g q r := by
      refine Finset.sum_bij (fun d _ => d % q) ?_ ?_ ?_ ?_
      · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt d hq.1.pos)
      · intro d1 h1 d2 h2 heq
        obtain ⟨hr1, hm1⟩ := Finset.mem_filter.mp h1
        obtain ⟨hr2, hm2⟩ := Finset.mem_filter.mp h2
        have hlt1 : d1 < q * M := Finset.mem_range.mp hr1
        have hlt2 : d2 < q * M := Finset.mem_range.mp hr2
        have hmodM : d1 ≡ d2 [MOD M] := by change d1 % M = d2 % M; rw [hm1, hm2]
        have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop_qM).mp ⟨heq, hmodM⟩
        change d1 % (q * M) = d2 % (q * M) at hm
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
      · intro r hr
        have hr_lt : r < q := Finset.mem_range.mp hr
        set cr := Nat.chineseRemainder hcop_qM r α
        set c := cr.val % (q * M)
        have hc_lt : c < q * M := Nat.mod_lt cr.val hqM_pos
        have hcq : c % q = r := by
          calc c % q = cr.val % q := Nat.mod_mod_of_dvd cr.val (dvd_mul_right q M)
            _ = r % q := cr.property.1
            _ = r := Nat.mod_eq_of_lt hr_lt
        have hcM : c % M = α := by
          calc c % M = cr.val % M := Nat.mod_mod_of_dvd cr.val (dvd_mul_left M q)
            _ = α % M := cr.property.2
            _ = α := Nat.mod_eq_of_lt hα
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, hcM⟩, hcq⟩
      · intro d _; exact hmod_w d
    rw [hbij, hzero_w]
  -- 2. Exact mirror-pair first-moment cancellation via involution d ↦ q * M - d!
  have hmirror_first : ∀ α : ℕ, 0 < α → α < M →
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
        (d : ℤ) * onePrimeStepKernel step g q d) +
      (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = M - α),
        (d : ℤ) * onePrimeStepKernel step g q d) = 0 := by
    intro α hα0 hαM
    have hbij : (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = M - α),
        (d : ℤ) * onePrimeStepKernel step g q d) =
        ∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          (((q * M : ℕ) : ℤ) * onePrimeStepKernel step g q d -
           (d : ℤ) * onePrimeStepKernel step g q d) := by
      refine Finset.sum_bij (fun d _ => q * M - d) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hd
        have hd_lt : d < q * M := Finset.mem_range.mp hr
        have hd_pos : 0 < d := by
          rcases Nat.eq_zero_or_pos d with rfl | hp
          · simp at hm; linarith [Nat.sub_add_cancel (le_of_lt hαM)]
          · exact hp
        have hsub_lt : q * M - d < q * M := Nat.sub_lt hqM_pos hd_pos
        have hsub_mod : (q * M - d) % M = α := by
          have hdiv := Nat.div_add_mod d M
          rw [hm] at hdiv
          have hq_gt : d / M < q := by
            by_contra hge; push Not at hge
            have : q * M ≤ M * (d / M) := by nlinarith
            linarith
          have hk_sub : q - 1 - d / M + (d / M) + 1 = q := by
            have h1 := Nat.sub_add_cancel (show d / M ≤ q - 1 by
              have := Nat.sub_add_cancel hq.1.pos; linarith)
            have h2 := Nat.sub_add_cancel hq.1.pos
            linarith
          have hrew : q * M - d = α + (q - 1 - d / M) * M := by
            have h1 := Nat.sub_add_cancel (le_of_lt hd_lt)
            have h2 := Nat.sub_add_cancel (le_of_lt hαM)
            nlinarith
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hαM]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsub_lt, hsub_mod⟩
      · intro d1 h1 d2 h2 heq
        have hlt1 : d1 < q * M := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        have hlt2 : d2 < q * M := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
        have h1' := Nat.sub_add_cancel (le_of_lt hlt1)
        have h2' := Nat.sub_add_cancel (le_of_lt hlt2)
        linarith
      · intro d hd
        obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hd
        have hd_lt : d < q * M := Finset.mem_range.mp hr
        have hd_pos : 0 < d := by
          rcases Nat.eq_zero_or_pos d with rfl | hp
          · simp at hm; linarith
          · exact hp
        have hsub_lt : q * M - d < q * M := Nat.sub_lt hqM_pos hd_pos
        have hsub_mod : (q * M - d) % M = M - α := by
          have hdiv := Nat.div_add_mod d M
          rw [hm] at hdiv
          have hq_gt : d / M < q := by
            by_contra hge; push Not at hge
            have : q * M ≤ M * (d / M) := by nlinarith
            linarith
          have hk_sub : q - 1 - d / M + (d / M) + 1 = q := by
            have h1 := Nat.sub_add_cancel (show d / M ≤ q - 1 by
              have := Nat.sub_add_cancel hq.1.pos; linarith)
            have h2 := Nat.sub_add_cancel hq.1.pos
            linarith
          have hrew : q * M - d = (M - α) + (q - 1 - d / M) * M := by
            have h1 := Nat.sub_add_cancel (le_of_lt hd_lt)
            have h2 := Nat.sub_add_cancel (le_of_lt hαM)
            nlinarith
          have hma_lt : M - α < M := Nat.sub_lt hM_pos hα0
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hma_lt]
        refine ⟨q * M - d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsub_lt, hsub_mod⟩, ?_⟩
        have h1 := Nat.sub_add_cancel (le_of_lt hd_lt)
        have h2 := Nat.sub_add_cancel (show q * M - d ≤ q * M from Nat.sub_le _ _)
        linarith
      · intro d hd
        have hd_le : d ≤ q * M := le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
        have hsub_z : ((q * M - d : ℕ) : ℤ) = ((q * M : ℕ) : ℤ) - (d : ℤ) := Nat.cast_sub hd_le
        have hsym : onePrimeStepKernel step g q (q * M - d) = onePrimeStepKernel step g q d := by
          rw [mul_comm q M] at hd_le ⊢
          exact heven_w M d hd_le
        rw [hsym, hsub_z]; ring
    rw [hbij, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero_modM α hαM, mul_zero, zero_sub]
    ring
  -- 3. Exact mirror-pair qM-periodicity!
  have hprog_shift : ∀ α L : ℕ, 0 < α → α < M →
      progFejerSum step g q M α (L + q * M) =
      progFejerSum step g q M α L -
        ∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          (d : ℤ) * onePrimeStepKernel step g q d := by
    intro α L hα0 hαM
    have hico_eq_range : ∀ N : ℕ,
        (Finset.Ico 1 N).filter (fun d => d % M = α) =
        (Finset.range N).filter (fun d => d % M = α) := by
      intro N; ext d; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hN⟩, hm⟩; exact ⟨hN, hm⟩
      · rintro ⟨hN, hm⟩
        have hd1 : 1 ≤ d := by
          rcases Nat.eq_zero_or_pos d with rfl | hp
          · simp at hm; linarith
          · exact hp
        exact ⟨⟨hd1, hN⟩, hm⟩
    unfold progFejerSum
    rw [hico_eq_range (L + q * M), hico_eq_range L]
    -- Split (range (L + q*M)).filter into d < q*M and q*M ≤ d!
    have hsplit : (∑ d ∈ (Finset.range (L + q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
        (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) +
        (∑ d ∈ (Finset.Ico (q * M) (L + q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) := by
      have hunion : (Finset.range (L + q * M)).filter (fun d => d % M = α) =
          (Finset.range (q * M)).filter (fun d => d % M = α) ∪
          (Finset.Ico (q * M) (L + q * M)).filter (fun d => d % M = α) := by
        ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hd, hm⟩
          rcases lt_or_ge d (q * M) with hlt | hge
          · exact Or.inl ⟨hlt, hm⟩
          · exact Or.inr ⟨⟨hge, hd⟩, hm⟩
        · rintro (⟨hlt, hm⟩ | ⟨⟨_, hd⟩, hm⟩)
          · exact ⟨by linarith, hm⟩
          · exact ⟨hd, hm⟩
      have hdisj_f : Disjoint ((Finset.range (q * M)).filter (fun d => d % M = α))
          ((Finset.Ico (q * M) (L + q * M)).filter (fun d => d % M = α)) := by
        rw [Finset.disjoint_left]
        intro d h1 h2
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        have hge := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
        linarith
      rw [hunion, Finset.sum_union hdisj_f]
    rw [hsplit]
    have hhead : (∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
        -(∑ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          (d : ℤ) * onePrimeStepKernel step g q d) := by
      have hpt : ∀ d ∈ (Finset.range (q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d =
          ((L + q * M : ℕ) : ℤ) * onePrimeStepKernel step g q d -
          (d : ℤ) * onePrimeStepKernel step g q d := by
        intro d hd
        have hle : d ≤ L + q * M := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hd).1; linarith
        rw [Nat.cast_sub hle]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hzero_modM α hαM, mul_zero, zero_sub]
    have htail : (∑ d ∈ (Finset.Ico (q * M) (L + q * M)).filter (fun d => d % M = α),
          ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
        ∑ d ∈ (Finset.range L).filter (fun d => d % M = α),
          ((L - d : ℕ) : ℤ) * onePrimeStepKernel step g q d := by
      refine Finset.sum_bij (fun d _ => d - q * M) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hico, hm⟩ := Finset.mem_filter.mp hd
        obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hico
        have hsub := Nat.sub_add_cancel hge
        have hltL : d - q * M < L := by linarith
        have hmod : (d - q * M) % M = α := by
          have h1 : (d - q * M + q * M) % M = (d - q * M) % M := Nat.add_mul_mod_self_right _ q M
          rw [hsub, hm] at h1; exact h1.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltL, hmod⟩
      · intro d1 h1 d2 h2 heq
        have hge1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).1
        have hge2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
        linarith [Nat.sub_add_cancel hge1, Nat.sub_add_cancel hge2]
      · intro d hd
        obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hd
        have hdL : d < L := Finset.mem_range.mp hr
        refine ⟨d + q * M, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨Nat.le_add_left (q * M) d, Nat.add_lt_add_right hdL (q * M)⟩, ?_⟩,
          Nat.add_sub_cancel d (q * M)⟩
        rw [Nat.add_mul_mod_self_right, hm]
      · intro d hd
        obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1
        have hsub := Nat.sub_add_cancel hge
        have hdiff : L + q * M - d = L - (d - q * M) := by
          have h1 := Nat.sub_add_cancel (le_of_lt hlt)
          have h2 := Nat.sub_add_cancel (show d - q * M ≤ L by linarith)
          linarith
        have hwk : onePrimeStepKernel step g q d = onePrimeStepKernel step g q (d - q * M) := by
          have hrew : d = (d - q * M) + M * q := by linarith
          conv_lhs => rw [hrew]
          exact hper_w M (d - q * M)
        rw [hdiff, hwk]
    rw [hhead, htail]; ring
  have hmirror_per : ∀ α L : ℕ, 0 < α → α < M →
      mirrorPairFejerSum step g q M α (L + q * M) = mirrorPairFejerSum step g q M α L := by
    intro α L hα0 hαM
    unfold mirrorPairFejerSum
    have hma0 : 0 < M - α := Nat.sub_pos_of_lt hαM
    have hmaM : M - α < M := Nat.sub_lt hM_pos hα0
    rw [hprog_shift α L hα0 hαM, hprog_shift (M - α) L hma0 hmaM]
    have h0 := hmirror_first α hα0 hαM
    linarith
  exact ⟨hzero_modM, hmirror_first, hmirror_per⟩

/-- Helper for `R9.5b`: exact 0th and 1st moments of `w_q` on the diagonal period
    `H₀ = {d ∈ [1, q * M] : M ∣ d}` (`∑ w_q = 0` and `∑ d * w_q = q * M * (q - 2)`). -/
theorem step_kernel_diagonal_period_moments
    {q M step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (hM : 1 ≤ M) (hcop_qM : Nat.Coprime q M)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let g := b₂ - b₁
    let H0 := (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0)
    (∑ d ∈ H0, onePrimeStepKernel step g q d) = 0 ∧
    (∑ d ∈ H0, (d : ℤ) * onePrimeStepKernel step g q d) =
      (q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ) := by
  dsimp only
  set g := b₂ - b₁
  set H0 := (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0)
  set S0 := (Finset.range (q * M)).filter (fun d => d % M = 0)
  have hM_pos : 0 < M := hM
  have hqM_pos : 0 < q * M := Nat.mul_pos hq.1.pos hM_pos
  have hzero_modM := (step_kernel_zero_mean_mod_M_and_mirror_periodicity hb hM hcop_qM hq).1
  have hper_w : ∀ k d : ℕ, onePrimeStepKernel step g q (d + k * q) = onePrimeStepKernel step g q d :=
    fun k d => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).1 q k d).2
  have heven_w : ∀ k d : ℕ, d ≤ k * q →
      onePrimeStepKernel step g q (k * q - d) = onePrimeStepKernel step g q d :=
    fun k d hle => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).2.1 q k d hle).2
  have hw0_clean : onePrimeStepKernel step g q 0 = 2 * ((q - 2 : ℕ) : ℤ) := by
    have h0 := centeredWaveAutocorr_exact_values (d := 0) hb hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    have h1 := h0.1
    rw [h0.2.1 (dvd_zero q)] at h1
    have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.1.ne_zero
    unfold onePrimeStepKernel
    have heq : (q : ℤ) * ((q : ℤ) * ((q - twinAutocorrForbiddenCount step g q 0 : ℕ) : ℤ) -
        ((q - 2 : ℕ) : ℤ) ^ 2) = (q : ℤ) * (2 * ((q - 2 : ℕ) : ℤ)) := by linarith
    exact mul_left_cancel₀ hq_ne heq
  have hsum_H0_zero : (∑ d ∈ H0, onePrimeStepKernel step g q d) = 0 := by
    have hbij : (∑ d ∈ H0, onePrimeStepKernel step g q d) =
        ∑ d ∈ S0, onePrimeStepKernel step g q d := by
      refine Finset.sum_bij (fun d _ => if d = q * M then 0 else d) ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hd
        obtain ⟨_, hle⟩ := Finset.mem_Icc.mp hicc
        by_cases he : d = q * M
        · simp only [eq_true he, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqM_pos, Nat.zero_mod M⟩
        · simp only [eq_false he, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hle he), hm⟩
      · intro d1 h1 d2 h2 heq
        have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        have h2' := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        by_cases e1 : d1 = q * M <;> by_cases e2 : d2 = q * M
        · rw [e1, e2]
        · simp only [eq_true e1, eq_false e2, ↓reduceIte] at heq; linarith
        · simp only [eq_false e1, eq_true e2, ↓reduceIte] at heq; linarith
        · simp only [eq_false e1, eq_false e2, ↓reduceIte] at heq; exact heq
      · intro d hd
        obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hd
        have hlt := Finset.mem_range.mp hr
        by_cases hd0 : d = 0
        · subst hd0
          refine ⟨q * M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqM_pos, le_rfl⟩,
            Nat.mul_mod_left q M⟩, by simp⟩
        · refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero hd0, le_of_lt hlt⟩, hm⟩, ?_⟩
          have hne : d ≠ q * M := ne_of_lt hlt
          simp only [eq_false hne, ↓reduceIte]
      · intro d _
        by_cases he : d = q * M
        · simp only [eq_true he, ↓reduceIte]
          rw [he, show q * M = 0 + M * q by ring, hper_w M 0]
        · simp only [eq_false he, ↓reduceIte]
    rw [hbij, hzero_modM 0 hM_pos]
  have hqM_mem : q * M ∈ H0 := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hqM_pos, le_rfl⟩, Nat.mul_mod_left q M⟩
  set H0' := H0.erase (q * M)
  have hsum_H0'_w : (∑ d ∈ H0', onePrimeStepKernel step g q d) = -(2 * ((q - 2 : ℕ) : ℤ)) := by
    have hadd := Finset.add_sum_erase H0 (onePrimeStepKernel step g q) hqM_mem
    have htop : onePrimeStepKernel step g q (q * M) = 2 * ((q - 2 : ℕ) : ℤ) := by
      rw [show q * M = 0 + M * q by ring, hper_w M 0, hw0_clean]
    rw [htop, hsum_H0_zero] at hadd
    linarith
  have hmem_inv : ∀ d ∈ H0', q * M - d ∈ H0' := by
    intro d hd
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
    obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hmem
    obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hicc
    have hlt : d < q * M := lt_of_le_of_ne hle hne
    have hsub_ne : q * M - d ≠ q * M := by have := Nat.sub_add_cancel hle; linarith
    have hsub_pos : 1 ≤ q * M - d := Nat.sub_pos_of_lt hlt
    have hsub_mod : (q * M - d) % M = 0 := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
      have hrew : q * M - d = (q - k) * M := by rw [hk, mul_comm M k, ← Nat.sub_mul]
      rw [hrew, Nat.mul_mod_left]
    exact Finset.mem_erase.mpr ⟨hsub_ne, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hsub_pos, Nat.sub_le _ _⟩, hsub_mod⟩⟩
  have hinv_H0' : (∑ d ∈ H0', (d : ℤ) * onePrimeStepKernel step g q d) =
      ∑ d ∈ H0', (((q * M : ℕ) : ℤ) * onePrimeStepKernel step g q d -
        (d : ℤ) * onePrimeStepKernel step g q d) := by
    refine Finset.sum_bij (fun d _ => q * M - d) (fun d hd => hmem_inv d hd) ?_ ?_ ?_
    · intro d1 h1 d2 h2 heq
      have hle1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).1).2
      have hle2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).1).2
      linarith [Nat.sub_add_cancel hle1, Nat.sub_add_cancel hle2]
    · intro d hd
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).1).2
      refine ⟨q * M - d, hmem_inv d hd, ?_⟩
      linarith [Nat.sub_add_cancel hle, Nat.sub_add_cancel (Nat.sub_le (q * M) d)]
    · intro d hd
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).1).2
      have hsub_z : ((q * M - d : ℕ) : ℤ) = ((q * M : ℕ) : ℤ) - (d : ℤ) := Nat.cast_sub hle
      have hsym : onePrimeStepKernel step g q (q * M - d) = onePrimeStepKernel step g q d := by
        rw [mul_comm q M] at hle ⊢
        exact heven_w M d hle
      rw [hsym, hsub_z]; ring
  have hsum_H0'_d : (∑ d ∈ H0', (d : ℤ) * onePrimeStepKernel step g q d) =
      -((q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_H0'_w, Nat.cast_mul] at hinv_H0'
    linarith
  have hsum_H0_d : (∑ d ∈ H0, (d : ℤ) * onePrimeStepKernel step g q d) =
      (q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ) := by
    rw [← Finset.add_sum_erase H0 (fun d => (d : ℤ) * onePrimeStepKernel step g q d) hqM_mem]
    have htop : onePrimeStepKernel step g q (q * M) = 2 * ((q - 2 : ℕ) : ℤ) := by
      rw [show q * M = 0 + M * q by ring, hper_w M 0, hw0_clean]
    rw [htop, hsum_H0'_d, Nat.cast_mul]; ring
  exact ⟨hsum_H0_zero, hsum_H0_d⟩

/-- **`R9.5b`:** Exact Diagonal Negative Linear Drift (`α = 0`, `M ∣ d`):
    every diagonal progression `(M, 0)` (`Coprime q M`) drifts **STRICTLY NEGATIVELY** at rate
    `progFejerSum step g q M 0 (L + q * M) = progFejerSum step g q M 0 L - q * M * (q - 2)`! -/
theorem step_kernel_diagonal_negative_linear_drift
    {q M step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (hM : 1 ≤ M) (hcop_qM : Nat.Coprime q M)
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) (L : ℕ) :
    let g := b₂ - b₁
    progFejerSum step g q M 0 (L + q * M) =
      progFejerSum step g q M 0 L - (q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ) := by
  dsimp only
  set g := b₂ - b₁
  have hmom := step_kernel_diagonal_period_moments hb hM hcop_qM hq
  have hper_w : ∀ k d : ℕ, onePrimeStepKernel step g q (d + k * q) = onePrimeStepKernel step g q d :=
    fun k d => ((autocorr_and_step_kernel_periodicity_and_even_symmetry (∅ : Finset ℕ) (step := step)
      (g := g)).1 q k d).2
  have hico_icc : ∀ N : ℕ,
      progFejerSum step g q M 0 N =
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d % M = 0),
        ((N - d : ℕ) : ℤ) * onePrimeStepKernel step g q d := by
    intro N
    unfold progFejerSum
    cases N with
    | zero => simp
    | succ k =>
      have hsub : (Finset.Ico 1 (k + 1)).filter (fun d => d % M = 0) ⊆
          (Finset.Icc 1 (k + 1)).filter (fun d => d % M = 0) :=
        Finset.filter_subset_filter _ (fun x hx => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx; exact Finset.mem_Icc.mpr ⟨h1, le_of_lt h2⟩)
      refine Finset.sum_subset hsub fun d hd hnot => ?_
      obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hd
      obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hicc
      have heq : d = k + 1 := by
        rcases eq_or_lt_of_le hle with h | hlt
        · exact h
        · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, hlt⟩, hm⟩))
      rw [heq, Nat.sub_self, Nat.cast_zero, zero_mul]
  rw [hico_icc (L + q * M), hico_icc L]
  have hsplit : (∑ d ∈ (Finset.Icc 1 (L + q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
      (∑ d ∈ (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) +
      (∑ d ∈ (Finset.Icc (q * M + 1) (L + q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) := by
    have hunion : (Finset.Icc 1 (L + q * M)).filter (fun d => d % M = 0) =
        (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0) ∪
        (Finset.Icc (q * M + 1) (L + q * M)).filter (fun d => d % M = 0) := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, hle⟩, hm⟩
        rcases le_or_gt d (q * M) with h | h
        · exact Or.inl ⟨⟨h1, h⟩, hm⟩
        · exact Or.inr ⟨⟨h, hle⟩, hm⟩
      · rintro (⟨⟨h1, hle⟩, hm⟩ | ⟨⟨hgt, hle⟩, hm⟩)
        · exact ⟨⟨h1, Nat.le_add_left_of_le hle⟩, hm⟩
        · exact ⟨⟨le_trans (Nat.le_add_left 1 (q * M)) hgt, hle⟩, hm⟩
    have hdisj_f : Disjoint ((Finset.Icc 1 (q * M)).filter (fun d => d % M = 0))
        ((Finset.Icc (q * M + 1) (L + q * M)).filter (fun d => d % M = 0)) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have hgt := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
      linarith
    rw [hunion, Finset.sum_union hdisj_f]
  rw [hsplit]
  have htail : (∑ d ∈ (Finset.Icc (q * M + 1) (L + q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
      ∑ d ∈ (Finset.Icc 1 L).filter (fun d => d % M = 0),
        ((L - d : ℕ) : ℤ) * onePrimeStepKernel step g q d := by
    refine Finset.sum_bij (fun d _ => d - q * M) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hd
      obtain ⟨hge, hle⟩ := Finset.mem_Icc.mp hicc
      have hsub := Nat.sub_add_cancel (show q * M ≤ d by linarith)
      have hmod : (d - q * M) % M = 0 := by
        have h1 : (d - q * M + q * M) % M = (d - q * M) % M := Nat.add_mul_mod_self_right _ q M
        rw [hsub, hm] at h1; exact h1.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, hmod⟩
    · intro d1 h1 d2 h2 heq
      have hge1 : q * M ≤ d1 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1]
      have hge2 : q * M ≤ d2 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1]
      linarith [Nat.sub_add_cancel hge1, Nat.sub_add_cancel hge2]
    · intro d hd
      obtain ⟨hicc, hm⟩ := Finset.mem_filter.mp hd
      obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hicc
      refine ⟨d + q * M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by linarith, Nat.add_le_add_right hle (q * M)⟩, ?_⟩,
        Nat.add_sub_cancel d (q * M)⟩
      rw [Nat.add_mul_mod_self_right, hm]
    · intro d hd
      obtain ⟨hge, hle⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hsub := Nat.sub_add_cancel (show q * M ≤ d by linarith)
      have hdiff : L + q * M - d = L - (d - q * M) := by
        have h1 := Nat.sub_add_cancel hle
        have h2 := Nat.sub_add_cancel (show d - q * M ≤ L by linarith)
        linarith
      have hwk : onePrimeStepKernel step g q d = onePrimeStepKernel step g q (d - q * M) := by
        have hrew : d = (d - q * M) + M * q := by linarith
        conv_lhs => rw [hrew]
        exact hper_w M (d - q * M)
      rw [hdiff, hwk]
  have hhead : (∑ d ∈ (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d) =
      -((q : ℤ) * (M : ℤ) * ((q - 2 : ℕ) : ℤ)) := by
    have hpt : ∀ d ∈ (Finset.Icc 1 (q * M)).filter (fun d => d % M = 0),
        ((L + q * M - d : ℕ) : ℤ) * onePrimeStepKernel step g q d =
        ((L + q * M : ℕ) : ℤ) * onePrimeStepKernel step g q d -
        (d : ℤ) * onePrimeStepKernel step g q d := by
      intro d hd
      have hle : d ≤ L + q * M := Nat.le_add_left_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      rw [Nat.cast_sub hle]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hmom.1, mul_zero, zero_sub, hmom.2]
  rw [hhead, htail]; ring

-- ============================================================================
-- SECTION 5: UNCONDITIONAL Var ≥ 0 AUTOCORR LOWER BOUND & SUPER-LENGTH q > L BAND
-- ============================================================================

/-- **`R9.6`:** Unconditional `Var ≥ 0` Autocorrelation Lower Bound & Super-Length (`q > L`) Band Criterion:
    1. For ANY finite prime set `Q` and ANY `L : ℕ`, `windowClippingVarianceInt ≥ 0` implies:
       `L^2 * Tw^2 - P * L * Tw ≤ 2 * P * ∑_{1 ≤ d < L} (L - d) * C_Q(d)`;
    2. For ANY new prime `q ∉ Q` with `L < q`, `¬ q ∣ (2 * g)`, and ANY finite set `R : Finset ℕ`
       covering the cross-resonant lags in `Ico 1 L` (covering ALL THREE super-length bands at once:
       `|R| = 0` for `q ≥ 3L - 1`, `|R| = 1` for `1.5 L < q < 3L - 1`, `|R| = 2` for `L < q ≤ 1.5 L`,
       where Probe 14 cleared `453/453` = `100%` of all primes `q > L`!):
       whenever `P * q * ∑_{d ∈ R} (L - d) * C_Q(d) ≤ 2 * (L^2 * Tw^2 - P * L * Tw)`,
       `Δ_step(q; Q, L) ≤ 0` AND (`Var(Q) ≤ P^2 * L * Tw ⇒ Var(insert q Q) ≤ P'^2 * L * Tw'`)! -/
theorem var_nonneg_autocorr_lower_bound_and_super_length_criterion
    (Q R : Finset ℕ) {q step b₁ b₂ L : ℕ} (hqnQ : q ∉ Q) (hb : b₁ ≤ b₂)
    (hQ : ∀ r ∈ Q, Nat.Prime r ∧ 5 ≤ r ∧ Nat.Coprime step r ∧ ¬ (r ∣ (b₂ - b₁)))
    (hq : Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hgap2 : ¬ (q ∣ (2 * (b₂ - b₁)))) :
    let g := b₂ - b₁
    let P := ∏ r ∈ Q, r
    let Tw := ∏ r ∈ Q, (r - 2)
    let Q' := insert q Q
    let P' := ∏ r ∈ Q', r
    let Tw' := ∏ r ∈ Q', (r - 2)
    let f := harmonicBothOpenInd Q step b₁ b₂
    let f' := harmonicBothOpenInd Q' step b₁ b₂
    let C_Q : ℕ → ℕ := fun d => ∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d)
    let S_Q : ℕ := ∑ d ∈ Finset.Ico 1 L, (L - d) * C_Q d
    let Δ_step : ℤ := ∑ d ∈ Finset.Ico 1 L,
      ((L - d : ℕ) : ℤ) * (C_Q d : ℤ) * onePrimeStepKernel step g q d
    (L : ℤ) ^ 2 * (Tw : ℤ) ^ 2 - (P : ℤ) * (L : ℤ) * (Tw : ℤ) ≤ 2 * (P : ℤ) * (S_Q : ℤ) ∧
    (L < q →
      (∀ d ∈ Finset.Ico 1 L,
        (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∨
         ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) → d ∈ R) →
      (P : ℤ) * (q : ℤ) * (∑ d ∈ R, ((L - d : ℕ) : ℤ) * (C_Q d : ℤ)) ≤
        2 * ((L : ℤ) ^ 2 * (Tw : ℤ) ^ 2 - (P : ℤ) * (L : ℤ) * (Tw : ℤ)) →
      Δ_step ≤ 0 ∧
      (windowClippingVarianceInt P L f ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) →
        windowClippingVarianceInt P' L f' ≤ (P' : ℤ) ^ 2 * (L : ℤ) * (Tw' : ℤ))) := by
  dsimp only
  set g := b₂ - b₁
  set P := ∏ r ∈ Q, r
  set Tw := ∏ r ∈ Q, (r - 2)
  set Q' := insert q Q
  set P' := ∏ r ∈ Q', r
  set Tw' := ∏ r ∈ Q', (r - 2)
  set f := harmonicBothOpenInd Q step b₁ b₂
  set f' := harmonicBothOpenInd Q' step b₁ b₂
  set C_Q : ℕ → ℕ := fun d => ∏ r ∈ Q, (r - twinAutocorrForbiddenCount step g r d)
  set S_Q : ℕ := ∑ d ∈ Finset.Ico 1 L, (L - d) * C_Q d
  set Δ_step : ℤ := ∑ d ∈ Finset.Ico 1 L,
    ((L - d : ℕ) : ℤ) * (C_Q d : ℤ) * onePrimeStepKernel step g q d
  have hP_pos : (0 : ℤ) < (P : ℤ) := by
    exact_mod_cast (Finset.prod_pos fun r hr => (hQ r hr).1.pos)
  have hcrit := closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ
  have hvar_nn : (0 : ℤ) ≤ windowClippingVarianceInt P L f := by
    unfold windowClippingVarianceInt
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvar_eq : windowClippingVarianceInt P L f =
      (P : ℤ) ^ 2 * ((L : ℤ) * (Tw : ℤ) + 2 * (S_Q : ℤ)) - (P : ℤ) * ((L : ℤ) * (Tw : ℤ)) ^ 2 := by
    rw [hcrit.2.2.1]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rfl
  have hS_lower : (L : ℤ) ^ 2 * (Tw : ℤ) ^ 2 - (P : ℤ) * (L : ℤ) * (Tw : ℤ) ≤ 2 * (P : ℤ) * (S_Q : ℤ) := by
    rw [hvar_eq] at hvar_nn
    have hfac : (0 : ℤ) ≤ (P : ℤ) * (2 * (P : ℤ) * (S_Q : ℤ) -
        ((L : ℤ) ^ 2 * (Tw : ℤ) ^ 2 - (P : ℤ) * (L : ℤ) * (Tw : ℤ))) := by linarith
    have h2 := nonneg_of_mul_nonneg_right hfac hP_pos
    linarith
  refine ⟨hS_lower, fun hLq hcov hcond => ?_⟩
  set A : ℕ → ℤ := fun d => ((L - d : ℕ) : ℤ) * (C_Q d : ℤ)
  have hA_nn : ∀ d : ℕ, (0 : ℤ) ≤ A d := fun d => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3p := one_prime_step_kernel_three_progression_and_selberg_factor (step := step)
    hq.1 hq.2.1 hq.2.2.2 hgap2
  have hΔ_eq : Δ_step =
      (q : ℤ) *
        (2 * (∑ d ∈ (Finset.Ico 1 L).filter (fun d : ℕ => q ∣ d), A d) +
         (∑ d ∈ (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)), A d) +
         (∑ d ∈ (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)), A d)) -
      4 * (∑ d ∈ Finset.Ico 1 L, A d) := h3p.2.2.2 L A
  have hfilt0 : (Finset.Ico 1 L).filter (fun d : ℕ => q ∣ d) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hqd
    obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
    linarith [Nat.le_of_dvd (by linarith) hqd]
  set Sm := (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ))
  set Sp := (Finset.Ico 1 L).filter (fun d : ℕ => (q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))
  have hSm_sub : Sm ⊆ R := fun d hd => hcov d (Finset.mem_filter.mp hd).1 (Or.inl (Finset.mem_filter.mp hd).2)
  have hSp_sub : Sp ⊆ R := fun d hd => hcov d (Finset.mem_filter.mp hd).1 (Or.inr (Finset.mem_filter.mp hd).2)
  have hdisj_mp : Disjoint Sm Sp := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    exact (h3p.1 d).2 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hsum_mp_le : (∑ d ∈ Sm, A d) + (∑ d ∈ Sp, A d) ≤ ∑ d ∈ R, A d := by
    rw [← Finset.sum_union hdisj_mp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSm_sub hSp_sub)
      fun d _ _ => hA_nn d
  have hsumA_eq : (∑ d ∈ Finset.Ico 1 L, A d) = (S_Q : ℤ) := by
    dsimp only [S_Q, A]; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ => (Nat.cast_mul _ _).symm
  have hΔ_le_one : Δ_step ≤ (q : ℤ) * (∑ d ∈ R, A d) - 4 * (S_Q : ℤ) := by
    rw [hΔ_eq, hfilt0, Finset.sum_empty, mul_zero, zero_add, hsumA_eq]
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    nlinarith
  have hΔ_le0 : Δ_step ≤ 0 := by
    have hP_mul : (P : ℤ) * Δ_step ≤ (P : ℤ) * ((q : ℤ) * (∑ d ∈ R, A d) - 4 * (S_Q : ℤ)) :=
      mul_le_mul_of_nonneg_left hΔ_le_one (le_of_lt hP_pos)
    have hP_nonpos : (P : ℤ) * Δ_step ≤ 0 := by
      dsimp only [A] at hP_mul
      linarith
    have h1 : (0 : ℤ) ≤ (P : ℤ) * (-Δ_step) := by linarith
    have h2 := nonneg_of_mul_nonneg_right h1 hP_pos
    linarith
  refine ⟨hΔ_le0, fun hsub => ?_⟩
  exact (one_prime_variance_step_recurrence_and_zero_mean_kernel Q (L := L) hqnQ hb hQ hq).2.2 hsub hΔ_le0

end

#print axioms gcd_reduced_single_hit_forbidden_count
#print axioms gcd_reduced_bisected_sub_poisson_convex_inheritance
#print axioms twin_6k_half_resonant_core_sub_poisson_inheritance
#print axioms one_prime_step_kernel_three_progression_and_selberg_factor
#print axioms autocorr_and_step_kernel_periodicity_and_even_symmetry
#print axioms single_prime_fejer_kernel_exact_and_sub_binomial_law
#print axioms twin_6k_single_prime_fejer_nonpos_and_sub_binomial_all_L
#print axioms step_kernel_zero_mean_mod_M_and_mirror_periodicity
#print axioms step_kernel_diagonal_period_moments
#print axioms step_kernel_diagonal_negative_linear_drift
#print axioms var_nonneg_autocorr_lower_bound_and_super_length_criterion

end ExactFlickerTheorem.TwinPrimes.Research.Gate3SharpCutoffFejerAndSelbergSymmetry
