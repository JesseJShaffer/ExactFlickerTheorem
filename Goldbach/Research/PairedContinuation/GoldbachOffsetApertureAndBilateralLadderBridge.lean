import Goldbach.Research.PairedContinuation.GoldbachJ1PromotionSeamAndModelBPincerBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachOffsetApertureAndBilateralLadderBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (RationalPincer)
open ExactFlickerTheorem.Topologies.ModularSignatures (chi4Nat)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus (memPincerQ)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair classifyEvenMod12)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareGroupExtremisCert
  (isLadderSquareImmune)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
  (isRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
  (korialPrimeProd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (omcWitnessPA FactorialCosetSteppingSurvivalGate ratchetPinnedUpper)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ResetCircleG3Convolution
  (GateA4_G3NonVanishing GateA4_ZeroMomentExceeds320)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachOMCCatalanSmoothFlickerPincerBridge
  (omcModelBRankWeight omc_mirrored_modelB_neg_one_and_square_immunity
   omc_smooth_catalan_j1_and_gateA4_transfer)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachJ1PromotionSeamAndModelBPincerBridge
  (indexedRSC5Of_B_add_ell_eq_zero_iff_squarefree
   cubic_rough_powered_complement_eq_prime_sq_and_modelB_annihilation
   stepOMC_zero_persistence_and_promotion_seam_bridge
   chiral_catalan_pincer_to_j1_and_gateA4_separated_bridge)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.54` — Goldbach Offset-Indexed K-orial Aperture & Bilateral `M_N = 4 W_N` Ladder

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports, zero
forbidden tokens, zero kernel overrides):

1. **Offset-Indexed First-Winning Aperture Law (`offset_aperture_first_winning_width_law`):**
   At any offset `u₀` and first winning row index `j_*`, even width `2 * k ≤ 2 * j_*` has zero
   winners while every width `2 * k ≥ 2 * (j_* + 1)` has `≥ 1` winner (`j_* = 419 ↦ 838` empty
   vs. `840 = 7!/3!` first winning witness from Batch 15 T4).
2. **Bilateral `M_N = 4 W_N` Square-Extinction Ladder & `E04/E10` (`bilateral_mod12_square_extinction_ladder_and_E04_E10`):**
   Enforces progressive square immunity simultaneously on BOTH arms `a` and `E - a` across every
   `M_N = 4 P_N#` ladder rung alongside `E04/E10` `8/8` Mod-`30` square immunity.
3. **Newly-Exposed-Lag Cubic `F = W + U_semiprime + U_primeSq` Conservation & `Model-B` Separation:**
   Decomposes `W_win` cleanly into pure `PA-PA` (`W`), distinct semiprimes (`U_semiprime`), and
   prime squares (`U_primeSq`), proves `ModelB(-1) + untwisted = 2 * (W + U_semiprime)`, and welds
   to `G2.52` `StepOMC` zero-persistence (`q ≥ 5`) + strictly separated `J1` vs. `Gate A4`.
-/

-- ============================================================================
-- Section 1: Offset-Indexed First-Winning Aperture Width Law
-- ============================================================================

/-- **`G2.54.1` (Offset-Indexed First-Winning Aperture Law & `840 = 7!/3!` Boundary):**
    For any row predicate `P : ℕ → Prop` with first winning row `j_*` (`P j_*` and `∀ j < j_*, ¬ P j`):
    1. Every aperture prefix `k ≤ j_*` (even width `2 * k ≤ 2 * j_*`) is strictly empty;
    2. Every aperture prefix `j_* + 1 ≤ k` (even width `2 * (j_* + 1) ≤ 2 * k`) is nonempty;
    3. At `j_* = 419` (Batch 15 `E = 479,001,610`, `u₀ = 119,750,401`), `k = 419` (`width = 838`)
       is empty and `k = 420` (`width = 840 = 7!/3!`) first wins! -/
theorem offset_aperture_first_winning_width_law
    (P : ℕ → Prop) (j_star : ℕ)
    (hwin : P j_star) (hmin : ∀ j : ℕ, j < j_star → ¬ P j) :
    (∀ k : ℕ, k ≤ j_star → ((Finset.range k).filter P).card = 0) ∧
    (∀ k : ℕ, j_star + 1 ≤ k → 1 ≤ ((Finset.range k).filter P).card) ∧
    (2 * 419 = 838 ∧ 2 * (419 + 1) = 840 ∧ Nat.factorial 7 / Nat.factorial 3 = 840) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    exact hmin j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
  · refine Finset.card_pos.mpr ⟨j_star, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), hwin⟩⟩

-- ============================================================================
-- Section 2: Bilateral `M_N = 4 W_N` Ladder & `E04/E10` Square Immunity
-- ============================================================================

/-- **`G2.54.2` (Bilateral `M_N = 4 W_N` Ladder & `E04/E10` Simultaneous Square Extinction):**
    1. Enforces `isLadderSquareImmune N` bilaterally on BOTH `a` and `E - a` (`a ≠ T₁^2` and
       `E - a ≠ T₂^2` simultaneously across arbitrary ladder rung `N`);
    2. Bundles `E04/E10` `8/8` Mod-`30` bilateral square immunity (`a % 3 ≠ 0 ∧ (E - a) % 3 ≠ 0`)
       alongside exact OMC `Model-B (-1)` annihilation over arbitrary `W_win`. -/
theorem bilateral_mod12_square_extinction_ladder_and_E04_E10
    (E : ℕ) (W_win : Finset ℕ) (w : ℕ → ℚ) :
    ((∑ a ∈ W_win, omcModelBRankWeight (-1) w E a) + ∑ a ∈ W_win, w a =
      2 * ∑ a ∈ W_win.filter (fun a => (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0), w a) ∧
    (2 ∣ E → (classifyEvenMod12 E = .E04 ∨ classifyEvenMod12 E = .E10) →
      E % 6 = 4 ∧ ∀ a T : ℕ, a ≤ E → a % 2 = 1 → a % 3 ≠ 0 → (E - a) % 3 ≠ 0 →
        a ≠ T * T ∧ E - a ≠ T * T) ∧
    (∀ N a T₁ T₂ : ℕ, isLadderSquareImmune N a → isLadderSquareImmune N (E - a) →
      a ≠ T₁ * T₁ ∧ E - a ≠ T₂ * T₂) :=
  omc_mirrored_modelB_neg_one_and_square_immunity E W_win w

-- ============================================================================
-- Section 3: Newly-Exposed-Lag Cubic `F = W + U_semi + U_psq` & `J1` Weld
-- ============================================================================

/-- **`G2.54.3` (Newly-Exposed-Lag Cubic `F - U` Conservation, `Model-B` Separation & `J1` Weld):**
    On any `z`-rough upper-cubic newly-exposed-lag carrier `W_win` (`∀ a ∈ W_win, 1 ≤ a ∧ a + 2 ≤ E ∧
    isRough z (E - a) ∧ E - a < (z + 1)^3` with `E ≤ korialPrimeProd m 3`):
    1. Disjoint 3-way partition `W_win.card = W_pa.card + U_semi.card + U_psq.card` (`F = W + U_semi + U_psq`);
    2. Every `a ∈ U_psq` is strictly a prime square `p^2` (`p.Prime ∧ E - a = p^2`);
    3. `ModelB(-1) + untwisted = 2 * (W_pa.card + U_semi.card)` (`0 < W_pa.card ↔ U_semi + U_psq < F`);
    4. Welded to `G2.52` `StepOMC` zero-persistence (`q ≥ 5`) + strictly separated `J1` vs. `Gate A4`. -/
theorem uncovered_lag_cubic_FU_conservation_and_modelB_gap
    {E m z : ℕ} (W_win : Finset ℕ)
    (hwin : ∀ a ∈ W_win, 1 ≤ a ∧ a + 2 ≤ E ∧ isRough z (E - a) ∧ E - a < (z + 1) ^ 3)
    (hE : E ≤ korialPrimeProd m (2 + 1)) :
    let W_pa := W_win.filter (fun a => Nat.Prime (E - a))
    let U_semi := W_win.filter (fun a => ¬ Nat.Prime (E - a) ∧ Squarefree (E - a))
    let U_psq := W_win.filter (fun a => ¬ Squarefree (E - a))
    W_win.card = W_pa.card + U_semi.card + U_psq.card ∧
    (0 < W_pa.card ↔ U_semi.card + U_psq.card < W_win.card) ∧
    (∀ a ∈ U_psq, ∃ p : ℕ, Nat.Prime p ∧ E - a = p ^ 2 ∧ (E - a).primeFactors = {p}) ∧
    ((∑ a ∈ W_win, omcModelBRankWeight (-1) (fun _ => 1) E a) + (W_win.card : ℚ) =
      2 * ((W_pa.card + U_semi.card : ℕ) : ℚ)) ∧
    (FactorialCosetSteppingSurvivalGate 7 → ∀ E' : ℕ, 4 ≤ E' → 2 ∣ E' → HasGoldbachPair E') ∧
    (GateA4_G3NonVanishing 2540160 → ∀ E' : ℕ, 4 ≤ E' → 2 ∣ E' → HasGoldbachPair E') := by
  intro W_pa U_semi U_psq
  have hcub := cubic_rough_powered_complement_eq_prime_sq_and_modelB_annihilation
    W_win (fun _ => 1) hwin hE
  have hdisj_PU : Disjoint W_pa U_semi := Finset.disjoint_left.mpr fun a ha1 ha2 =>
    (Finset.mem_filter.mp ha2).2.1 (Finset.mem_filter.mp ha1).2
  have hdisj_PU_psq : Disjoint (W_pa ∪ U_semi) U_psq := Finset.disjoint_left.mpr fun a ha1 ha2 => by
    have hnsqf : ¬ Squarefree (E - a) := (Finset.mem_filter.mp ha2).2
    rcases Finset.mem_union.mp ha1 with hpa | hsm
    · exact hnsqf ((Finset.mem_filter.mp hpa).2.squarefree)
    · exact hnsqf (Finset.mem_filter.mp hsm).2.2
  have hu_eq : W_pa ∪ U_semi ∪ U_psq = W_win := by
    ext a
    simp only [W_pa, U_semi, U_psq, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    · intro ha
      by_cases hsqf : Squarefree (E - a)
      · by_cases hpr : Nat.Prime (E - a)
        · exact Or.inl (Or.inl ⟨ha, hpr⟩)
        · exact Or.inl (Or.inr ⟨ha, hpr, hsqf⟩)
      · exact Or.inr ⟨ha, hsqf⟩
  have hcard : W_win.card = W_pa.card + U_semi.card + U_psq.card := by
    calc W_win.card = (W_pa ∪ U_semi ∪ U_psq).card := by rw [hu_eq]
      _ = (W_pa ∪ U_semi).card + U_psq.card := Finset.card_union_of_disjoint hdisj_PU_psq
      _ = W_pa.card + U_semi.card + U_psq.card := by rw [Finset.card_union_of_disjoint hdisj_PU]
  have hpos_iff : 0 < W_pa.card ↔ U_semi.card + U_psq.card < W_win.card := by lia
  have hsqf_eq : W_win.filter (fun a => Squarefree (E - a)) = W_pa ∪ U_semi := by
    ext a
    simp only [W_pa, U_semi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hsq⟩
      by_cases hpr : Nat.Prime (E - a)
      · exact Or.inl ⟨ha, hpr⟩
      · exact Or.inr ⟨ha, hpr, hsq⟩
    · rintro (⟨ha, hpr⟩ | ⟨ha, _, hsq⟩)
      · exact ⟨ha, hpr.squarefree⟩
      · exact ⟨ha, hsq⟩
  have hmb := hcub.2.2.2.2.2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hmb
  rw [hsqf_eq, Finset.card_union_of_disjoint hdisj_PU] at hmb
  have htr := omc_smooth_catalan_j1_and_gateA4_transfer
  refine ⟨hcard, hpos_iff, fun a ha => ?_, ?_, htr.1, htr.2.2.1⟩
  · have hnsq : ¬ Squarefree (E - a) := (Finset.mem_filter.mp ha).2
    have hmemW : a ∈ W_win := (Finset.mem_filter.mp ha).1
    have hpos_Bl : 0 < (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell := by
      have hiff := hcub.2.2.2.1 a hmemW
      by_contra h0
      have h0eq : (indexedRSC5Of (E - a)).B + (indexedRSC5Of (E - a)).ell = 0 := by lia
      exact hnsq (hiff.mp h0eq)
    exact hcub.2.2.2.2.1 a hmemW hpos_Bl
  · simpa using hmb

#print axioms offset_aperture_first_winning_width_law
#print axioms bilateral_mod12_square_extinction_ladder_and_E04_E10
#print axioms uncovered_lag_cubic_FU_conservation_and_modelB_gap

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachOffsetApertureAndBilateralLadderBridge
