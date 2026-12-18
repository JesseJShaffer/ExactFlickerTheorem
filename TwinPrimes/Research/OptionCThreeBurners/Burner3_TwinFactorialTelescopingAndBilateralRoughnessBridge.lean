import TwinPrimes.Research.OptionCThreeBurners.Burner3_TwinMultiWave21MomentAndSignedPhaseP5Bridge
import Goldbach.Research.OptionCThreeBurners.Burner1_KorialValuationSlidingE1E2E4E6AndTelescopingBridge
import Goldbach.Research.LegendreFirstOwner.LegendreFactorGammaPromotionE5E7AndScalingBoundsB1B5Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.OptionCThreeBurners.Burner3_TwinFactorialTelescopingAndBilateralRoughnessBridge

open scoped BigOperators
open ExactFlickerTheorem.TwinPrimes.Research.OptionCThreeBurners.Burner3_TwinShortBankMomentMarginAndPrimeSqGapBridge
  (primeSqSixSeamWindow)
open ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.Burner1_KorialValuationSlidingE1E2E4E6AndTelescopingBridge
  (factTelescope factTelescope_all_aligned factTelescope_weighted_sum_eq
   b3_factTelescope_card_le_flog_sq b3_uncovered_edge_bound)
open ExactFlickerTheorem.Goldbach.Research.LegendreFirstOwner.LegendreFactorGammaPromotionE5E7AndScalingBoundsB1B5Bridge
  (bilateralNu b2_bilateral_paired_roughness_discrepancy)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
  (flog)

section

/-!
# Burner 3 (Twin Primes — `79/79` Zero-Debt!) — `E4/B3` Maximal Aligned Factorial Telescoping & `B2` Bilateral Paired-Roughness Discrepancy on Twin `6`-Seam Windows (`v3.88.0`)

Pure-discrete `ℕ / ℤ / ℚ` bridge (`0 ℝ/ℂ`, `LAW-1`–`LAW-5` clean, zero forbidden tokens) advancing
`TwinPrimes/Research/` to **`79/79` zero-debt** and formalizing Leg 3 (`StageD5CarbonStages234Lab_v388`, `W2`):

1. **Exact Odd-Prime Twin Orbit Constant (`twin_bilateralNu_eq_two`):**
   Every odd prime `q ≥ 3` satisfies `¬ ((q : ℤ) ∣ (-2 : ℤ))`, locking `bilateralNu (-2) q = 2`
   (the exact bilateral pair `(x, x + 2)` removes `2` residues mod `q`: `0` and `-2 mod q`).
2. **Exact Mod-30 Twin Base Slots (`twin_mod30_admissible_slots`):**
   Certifies `{11, 17, 29}` (`card = 3`) as the exact admissible residues mod `30` with both `r` and `r + 2` coprime to `30`.
3. **Universal Twin `6`-Seam Bilateral Paired-Roughness Discrepancy (`twin_bilateral_paired_roughness_discrepancy`):**
   Specializes `B2` at `E = -2` onto ANY nonempty Twin base slot set `R` and ANY odd external prime set `Q` (`q ∤ W`):
   `|C_twin / (Γ · #R) - ∏_{q ∈ Q} (1 - 2 / q)| ≤ (3 ^ |Q| - 1) / Γ`.
4. **`E4/B3` Factorial Telescoping on Prime-Square `6`-Seam Windows (`twin_primeSq_factorial_telescoping_conservation`):**
   Decomposes any weighted sum over `primeSqSixSeamWindow p₁ p₂` into at most `(flog L)^2` aligned
   `k!`-waves with zero loss and uncovered edge cap `≤ min L (2 * (k0! - 1))`.
-/

/-! ## Section 1: Odd-Prime Twin Orbit `ν_q = 2` & Universal Twin `B2` Bilateral Discrepancy -/

/-- For every odd prime `q ≥ 3`, `¬ ((q : ℤ) ∣ -2)` so `bilateralNu (-2) q = 2`. -/
theorem twin_bilateralNu_eq_two {q : ℕ} (hq3 : 3 ≤ q) :
    bilateralNu (-2 : ℤ) q = 2 := by
  unfold bilateralNu
  apply ite_eq_right
  intro hd
  have hd2 : (q : ℤ) ∣ (2 : ℤ) := by
    obtain ⟨c, hc⟩ := hd
    exact ⟨-c, by linarith⟩
  have hdN : q ∣ 2 := Int.ofNat_dvd.mp hd2
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdN
  linarith

/-- Divisibility equivalence connecting `E = -2` in `B2` to physical Twin arms `(n, n + 2)`:
    `((q : ℤ) ∣ (-2 : ℤ) - (n : ℤ)) ↔ q ∣ (n + 2)`. -/
theorem twin_negTwo_sub_dvd_iff (q n : ℕ) :
    ((q : ℤ) ∣ ((-2 : ℤ) - (n : ℤ))) ↔ q ∣ (n + 2) := by
  have hneg : (-2 : ℤ) - (n : ℤ) = -(((n + 2 : ℕ) : ℤ)) := by push_cast; ring
  rw [hneg, dvd_neg, Int.ofNat_dvd]

/-- Exact mod-30 Twin `6`-seam admissible slot set `{11, 17, 29}` (`card = 3`). -/
theorem twin_mod30_admissible_slots :
    ((Finset.range 30).filter fun r => Nat.Coprime r 30 ∧ Nat.Coprime (r + 2) 30) =
      ({11, 17, 29} : Finset ℕ) ∧
    ((Finset.range 30).filter fun r => Nat.Coprime r 30 ∧ Nat.Coprime (r + 2) 30).card = 3 := by
  exact ⟨rfl, rfl⟩

/-- **Universal Twin Primes Bilateral Paired-Roughness Discrepancy Theorem (`B2` at `E = -2`, Pure `ℚ`):**
    For any stride `W`, wave count `Γ > 0`, nonempty base slots `R` (`x0 : ℕ → ℕ`), and odd external primes
    `Q` (`q ≥ 3, q ∤ W`), the survival count of Twin pairs `(x0 r + t*W, x0 r + t*W + 2)` coprime to `Q`
    obeys `|C_twin / (Γ · #R) - ∏_{q ∈ Q} (1 - 2 / q)| ≤ (3 ^ |Q| - 1) / Γ`. -/
theorem twin_bilateral_paired_roughness_discrepancy {W Γ : ℕ}
    (hΓ : 0 < Γ) (R : Finset ℕ) (hR : R.Nonempty) (x0 : ℕ → ℕ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 3 ≤ q ∧ ¬ q ∣ W) :
    let C_twin : ℕ := ∑ r ∈ R, ((Finset.range Γ).filter fun t =>
      ∀ q ∈ Q, ¬ (q ∣ (x0 r + t * W)) ∧ ¬ (q ∣ (x0 r + t * W + 2))).card
    |(C_twin : ℚ) / ((Γ : ℚ) * (R.card : ℚ)) - ∏ q ∈ Q, (1 - (2 : ℚ) / (q : ℚ))| ≤
      ((3 : ℚ) ^ Q.card - 1) / (Γ : ℚ) := by
  dsimp only
  have hB2 := b2_bilateral_paired_roughness_discrepancy (E := (-2 : ℤ)) (W := W) (Γ := Γ)
    hΓ R hR x0 Q (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.2⟩)
  dsimp only at hB2
  have hC_eq :
      (∑ r ∈ R, ((Finset.range Γ).filter fun t =>
        ∀ q ∈ Q, ¬ ((q : ℤ) ∣ ((x0 r + t * W : ℕ) : ℤ)) ∧
          ¬ ((q : ℤ) ∣ ((-2 : ℤ) - ((x0 r + t * W : ℕ) : ℤ)))).card) =
      (∑ r ∈ R, ((Finset.range Γ).filter fun t =>
        ∀ q ∈ Q, ¬ (q ∣ (x0 r + t * W)) ∧ ¬ (q ∣ (x0 r + t * W + 2))).card) := by
    refine Finset.sum_congr rfl fun r _ => congrArg Finset.card ?_
    ext t
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => forall₂_congr fun q _ => ?_
    rw [Int.ofNat_dvd, twin_negTwo_sub_dvd_iff]
  have hD_eq :
      (∏ q ∈ Q, (1 - (bilateralNu (-2 : ℤ) q : ℚ) / (q : ℚ))) =
      ∏ q ∈ Q, (1 - (2 : ℚ) / (q : ℚ)) :=
    Finset.prod_congr rfl fun q hq => by
      rw [twin_bilateralNu_eq_two (hQ q hq).2.1]; norm_num
  have hP_eq :
      (∏ q ∈ Q, (1 + (bilateralNu (-2 : ℤ) q : ℚ))) = (3 : ℚ) ^ Q.card := by
    have hcon : (∏ q ∈ Q, (1 + (bilateralNu (-2 : ℤ) q : ℚ))) = ∏ _q ∈ Q, (3 : ℚ) :=
      Finset.prod_congr rfl fun q hq => by
        rw [twin_bilateralNu_eq_two (hQ q hq).2.1]; norm_num
    rw [hcon, Finset.prod_const]
  rw [hC_eq, hD_eq, hP_eq] at hB2
  exact hB2

/-! ## Section 2: `E4/B3` Maximal Aligned Factorial Telescoping on `primeSqSixSeamWindow p₁ p₂` -/

/-- Exact weighted sum conservation + `(flog L)^2` tile bound + `2(k0! - 1)` edge cap for ANY
    `ℤ`-valued Twin witness weight `g` (e.g. `P5_2D` or `SignedPhaseP5`) over `primeSqSixSeamWindow p₁ p₂`. -/
theorem twin_primeSq_factorial_telescoping_conservation (g : ℕ → ℤ) {p₁ p₂ k0 : ℕ}
    (hnonempty : (p₁ ^ 2 + 1) / 6 + 1 < (p₂ ^ 2 - 2) / 6 + 1) :
    let L := (p₁ ^ 2 + 1) / 6 + 1
    let U := (p₂ ^ 2 - 2) / 6 + 1
    let tiles := factTelescope (flog (U - L)) L U
    (∀ t ∈ tiles, 1 ≤ t.1 ∧ t.1 ≤ flog (U - L) ∧ t.2.2 = t.2.1 + t.1.factorial ∧ t.1.factorial ∣ t.2.1) ∧
    (tiles.map fun t => ∑ m ∈ Finset.Ico t.2.1 t.2.2, g m).sum =
      ∑ m ∈ primeSqSixSeamWindow p₁ p₂, g m ∧
    tiles.length ≤ flog (U - L) * flog (U - L) ∧
    (let step := k0.factorial
     let first := ((L + step - 1) / step) * step
     let last := (U / step) * step
     (if first < last then (first - L) + (U - last) else U - L) ≤ min (U - L) (2 * (step - 1))) := by
  dsimp only
  set L := (p₁ ^ 2 + 1) / 6 + 1
  set U := (p₂ ^ 2 - 2) / 6 + 1
  have hpos : 0 < U - L := Nat.sub_pos_of_lt hnonempty
  have hf1 : 1 ≤ flog (U - L) :=
    ExactFlickerTheorem.Research.FLogPLogGLogCurves.factorialRuler.start hpos
  have hwin : Finset.Ico L U = primeSqSixSeamWindow p₁ p₂ := by
    unfold primeSqSixSeamWindow
    ext m
    simp only [Finset.mem_Ico, Finset.mem_Icc, L, U]
    exact and_congr_right fun _ => Nat.lt_succ_iff
  refine ⟨factTelescope_all_aligned (flog (U - L)) L U, ?_,
    b3_factTelescope_card_le_flog_sq hnonempty, b3_uncovered_edge_bound k0 L U⟩
  rw [← hwin]
  exact factTelescope_weighted_sum_eq g hf1 hnonempty.le

end

end ExactFlickerTheorem.TwinPrimes.Research.OptionCThreeBurners.Burner3_TwinFactorialTelescopingAndBilateralRoughnessBridge
