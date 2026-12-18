import RiemannHypothesis.Research.LegendreMod24PrimitiveCharacterBounds
import RiemannHypothesis.Research.LegendreKlein4R1UnconditionalHeightRateAndWall825Bridge

set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.LegendreOrder8R1Mod24UnconditionalWallBridge
noncomputable section

open Finset
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendrePrimitiveCharacterHeightRateAndWall252Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreKlein4R1UnconditionalHeightRateAndWall825Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreMod24PrimitiveCharacterBounds
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {a b N : ℕ}

/-!
# `v3.81.0` Module 2B — Unconditional Order-8 `R1(24)` (`q ≡ 1 mod 24`) `heightRate` Ceiling & Doubled All-`N` `1,649.20 / 907.06 / 604.70` Adaptive & `18.18 / 10 / 6.67` Fixed-`M` Walls

Analytic (`Compiled ℝ/ℂ folder`, zero classical-choice opens, `0` forbidden tokens, `0` overrides)
unconditional `hrho`-free Order-8 `R1(24)` Legendre prime-survival wall stack combining all 7
primitive Mod-24 character bounds (`C_{R1(24)} = 4093/320 < 13`):
- **`R1(24) @ icbrtNat (N^2 + 2*N)` (`N ≥ 2^6609`, `ρ ≤ 11/200`):** Adaptive **`1,649.20`** (`2×` `824.60`, `33.6×` Astra `49.024`!) & `1,699.44` (`M ≥ 100`), Fixed-`M` **`200 / 11`** (`≈ 18.182`).
- **`R1(24) @ N.sqrt` (`N ≥ 2^2828`, `ρ ≤ 1/10`):** Adaptive **`907.06`** & Fixed-`M` **`10`**.
- **`R1(24) @ icbrtNat N` (`s = 3.00`, `N ≥ 2^4476`, `ρ ≤ 3/20`):** Adaptive **`604.70`**, Fixed-`M` **`20 / 3`**, & Exact Species Dyadic Support Floor fusion!
-/

private lemma chiM4Int_eq_chi4Nat_b (n : ℕ) : chiM4Int n = chi4Nat n := rfl
private lemma chiM3Int_eq_chi3Nat_b (n : ℕ) : chiM3Int n = chi3Nat n := rfl
private lemma chiP12Int_eq_chi12Z_b (n : ℕ) : chiP12Int n = chi12Z n := rfl

-- Section 4: Unconditional Order-8 `R1(24)` Eighth-Bank `heightRate` Ceiling
-- ============================================================================

/-- **HEADLINE 1 — Unconditional Order-8 `R1(24)` Eighth-Bank `heightRate` Ceiling (`∀ 3 ≤ a ≤ b`):**
  `heightRate (quadPrimes r1_24Accept a b) ≤ (1 / 8) * log (log b / log a) + 13 / log a`! -/
theorem heightRate_r1_24Accept_le (ha : 3 ≤ a) (hab : a ≤ b) :
    (heightRate (quadPrimes r1_24Accept a b) : ℝ) ≤
      (1 / 8 : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (13 : ℝ) / Real.log (a : ℝ) := by
  let w8 : ℕ → ℝ := fun d =>
    1 + (chiM4Int d : ℝ) + (chiM3Int d : ℝ) + (chiP12Int d : ℝ) +
      (chiP8Int d : ℝ) + (chiM8Int d : ℝ) + (chiP24Int d : ℝ) + (chiM24Int d : ℝ)
  let sw : ℕ → ℝ := fun d => w8 d * mangoldtReal d / (d : ℝ)
  let ls : ℕ → ℝ := fun d => Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)
  have h8 : 8 * (heightRate (quadPrimes r1_24Accept a b) : ℝ) ≤
      ∑ d ∈ Ioc a b, sw d * (Real.log (d : ℝ))⁻¹ := by
    unfold heightRate quadPrimes gapPrimes sw
    rw [Rat.cast_sum, mul_sum, sum_filter, sum_filter]
    refine sum_le_sum fun d hd => ?_
    have hd3 : 3 < d := lt_of_le_of_lt ha (mem_Ioc.mp hd).1
    have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by linarith)
    have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hdR
    have hw8_nn : 0 ≤ w8 d := by
      have hfac : w8 d = (1 + (chiM3Int d : ℝ)) * (1 + (chiP8Int d : ℝ)) * (1 + (chiM8Int d : ℝ)) := by
        have hm4 : (chiP8Int d : ℝ) * (chiM8Int d : ℝ) = (chiM4Int d : ℝ) := by
          exact_mod_cast chiP8_mul_chiM8_eq_chiM4 d
        dsimp only [w8]
        unfold chiP12Int chiP24Int chiM24Int
        push_cast
        linear_combination -(1 + (chiM3Int d : ℝ)) * hm4
      rw [hfac]
      have h3l : (-1 : ℝ) ≤ (chiM3Int d : ℝ) := by
        rw [chiM3Int_eq_chi3Nat_b]; exact_mod_cast (abs_le.mp (abs_chi3Nat_le_one d)).1
      have hp8l : (-1 : ℝ) ≤ (chiP8Int d : ℝ) := by exact_mod_cast (abs_le.mp (abs_chiP8Int_le_one d)).1
      have hm8l : (-1 : ℝ) ≤ (chiM8Int d : ℝ) := by exact_mod_cast (abs_le.mp (abs_chiM8Int_le_one d)).1
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    by_cases hp : d.Prime
    · have hlam : mangoldtReal d = Real.log (d : ℝ) := by
        rw [mangoldtReal, ite_eq_left hp.isPrimePow, hp.minFac_eq]
      have hd2 : d % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
        · exfalso
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)
          linarith
        · exact h1
      have hd3ne : d % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
        linarith
      have h1d : chi1Mod24Int d = 1 := by simp [chi1Mod24Int, hd2, hd3ne]
      have hchiR : w8 d = if r1_24Accept d then (8 : ℝ) else 0 := by
        have hcast : w8 d = ((∑ i : Fin 8, mod24CharAt i d : ℤ) : ℝ) := by
          rw [sum_mod24CharAt_eq, h1d]
          dsimp only [w8]
          push_cast; ring
        rw [hcast, mod24_sum_eight_chars_eq_eight_indicator_r1_24 hd2 hd3ne]
        unfold r1_24Accept
        split_ifs <;> norm_num
      rw [hlam, hchiR]
      by_cases hacc : r1_24Accept d
      · simp only [hp, hacc, ↓reduceIte]
        push_cast
        field_simp [hlogd.ne', (show (d : ℝ) ≠ 0 by linarith)]
        exact le_rfl
      · simp only [hp, hacc, ↓reduceIte, zero_mul, zero_div, le_refl]
    · simp only [hp, ↓reduceIte]
      exact mul_nonneg (div_nonneg (mul_nonneg hw8_nn (mangoldtReal_nonneg_m2 d)) (by positivity))
        (by positivity)
  set Btot : ℝ := 57 / 16 + 19 / 4 + 71 / 10 + 41 / 4 + 9 / 2 + 21 / 2 + 9
  have hband (m : ℕ) (hm : 0 < m) :
      -(1 + Btot) ≤ (∑ d ∈ Icc 1 m, sw d) - Real.log (m : ℝ) ∧
      (∑ d ∈ Icc 1 m, sw d) - Real.log (m : ℝ) ≤ 2 + Btot := by
    have hsplit : ∑ d ∈ Icc 1 m, sw d =
        recipPrimePowerMass m + charSMass chi4Nat m + charSMass chi3Nat m + charSMass chi12Z m +
          charSMass chiP8Int m + charSMass chiM8Int m + charSMass chiP24Int m + charSMass chiM24Int m := by
      unfold sw w8 recipPrimePowerMass charSMass
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [chiM4Int_eq_chi4Nat_b, chiM3Int_eq_chi3Nat_b, chiP12Int_eq_chi12Z_b]; ring
    rw [hsplit]
    obtain ⟨hl, hu⟩ := reciprocal_primePower_log_sandwich hm
    obtain ⟨s4l, s4u⟩ := abs_le.mp (charSMass_chi4_abs_le hm)
    obtain ⟨s3l, s3u⟩ := abs_le.mp (charSMass_chi3_abs_le hm)
    obtain ⟨s12l, s12u⟩ := abs_le.mp (charSMass_chi12_abs_le hm)
    obtain ⟨sp8l, sp8u⟩ := abs_le.mp (charSMass_chiP8_abs_le hm)
    obtain ⟨sm8l, sm8u⟩ := abs_le.mp (charSMass_chiM8_abs_le hm)
    obtain ⟨sp24l, sp24u⟩ := abs_le.mp (charSMass_chiP24_abs_le hm)
    obtain ⟨sm24l, sm24u⟩ := abs_le.mp (charSMass_chiM24_abs_le hm)
    constructor <;> (dsimp only [Btot]; linarith)
  have hls_sum (m : ℕ) (ham : a ≤ m) : ∑ d ∈ Ioc a m, ls d = Real.log (m : ℝ) - Real.log (a : ℝ) := by
    induction m, ham using Nat.le_induction with
    | base => simp
    | succ j hj ih => rw [sum_Ioc_succ_top hj, ih]; unfold ls; rw [Nat.add_sub_cancel]; ring
  have hls_damp : ∑ d ∈ Ioc a b, ls d * (Real.log (d : ℝ))⁻¹ ≤
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := by
    clear h8
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [sum_Ioc_succ_top hj]
      have hj2 : 2 ≤ j := le_trans (by norm_num) (ha.trans hj)
      have hjR : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (show 1 < j by linarith)
      have hlj := Real.log_pos hjR
      have hlj1 := Real.log_pos (show (1 : ℝ) < ((j + 1 : ℕ) : ℝ) by push_cast; linarith)
      have hstep := Real.log_le_sub_one_of_pos (div_pos hlj hlj1)
      rw [Real.log_div hlj.ne' hlj1.ne', div_eq_mul_inv] at hstep
      have hterm : ls (j + 1) * (Real.log ((j + 1 : ℕ) : ℝ))⁻¹ ≤
          Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ)) := by
        unfold ls; rw [Nat.add_sub_cancel, sub_mul, mul_inv_cancel₀ hlj1.ne']; linarith
      linarith
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by linarith)
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by linarith)
  have hf (m : ℕ) (hm : a ≤ m) (_ : m ≤ b) : ∑ j ∈ Ioc a m, (sw j - ls j) ≤ 3 + 2 * Btot := by
    rw [sum_sub_distrib, hls_sum m hm]
    have ha0 : 0 < a := by linarith
    have hsum := sum_Icc_add_Ioc_m2 sw hm
    linarith [(hband a ha0).1, (hband m (ha0.trans_le hm)).2]
  have hw (j : ℕ) (hj : a < j) : (Real.log ((j + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (j : ℝ))⁻¹ :=
    inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1 < j by linarith)))
      (Real.log_le_log (by exact_mod_cast (show 0 < j by linarith)) (by push_cast; linarith))
  have hp : 0 ≤ (Real.log ((b + 1 : ℕ) : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.log_nonneg (by push_cast; linarith))
  have hd := damped_cut_upper_m2 (fun j => sw j - ls j) (fun d => (Real.log (d : ℝ))⁻¹) hab hf hp hw
  simp only [sub_mul, sum_sub_distrib] at hd
  have ha_inv : (Real.log ((a + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (a : ℝ))⁻¹ :=
    inv_anti₀ (Real.log_pos ha1) (Real.log_le_log (by linarith) (by push_cast; linarith))
  have hBnn : (0 : ℝ) ≤ 3 + 2 * Btot := by unfold Btot; norm_num
  have hmul : (3 + 2 * Btot) * (Real.log ((a + 1 : ℕ) : ℝ))⁻¹ ≤ (3 + 2 * Btot) / Real.log (a : ℝ) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ha_inv hBnn
  have hlogdiv : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) =
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) :=
    Real.log_div (Real.log_pos hb1).ne' (Real.log_pos ha1).ne'
  have hC : (3 + 2 * Btot) / Real.log (a : ℝ) ≤ 8 * ((13 : ℝ) / Real.log (a : ℝ)) := by
    rw [show 8 * ((13 : ℝ) / Real.log (a : ℝ)) = 104 / Real.log (a : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by unfold Btot; norm_num) (Real.log_pos ha1).le
  linarith

-- ============================================================================
-- Section 5: Doubled Unconditional `hrho`-Free All-`N` `R1(24)` Prime-Survival Walls
-- ============================================================================

private lemma one_lt_two_pow_m2 {e : ℕ} (he : 1 ≤ e) : 1 < 2 ^ e :=
  lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) he)

private lemma three_le_two_pow_m2 {e : ℕ} (he : 2 ≤ e) : 3 ≤ 2 ^ e :=
  le_trans (by norm_num : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) he)

private lemma four_le_two_pow_m2 {e : ℕ} (he : 2 ≤ e) : 4 ≤ 2 ^ e :=
  le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) he)

private lemma log_ge_two_pow_m2 {m e : ℕ} {L : ℝ} (hm : 2 ^ e ≤ m)
    (heL : L ≤ (e : ℝ) * (842 / 1215 : ℝ)) : L ≤ Real.log (m : ℝ) := by
  have hmR : (2 : ℝ) ^ e ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ e) hmR
  rw [Real.log_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.1 (Nat.cast_nonneg e)
  linarith

private lemma log_three_halves_le_m2 : Real.log (3 / 2 : ℝ) ≤ 4057 / 10000 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [log_three_sandwich.2, log_two_atanh_threeTerm_sandwich.1]

private lemma icbrt_le_self_m2 {n : ℕ} : icbrtNat n ≤ n := by
  by_contra hgt
  have hle : n + 1 ≤ icbrtNat n := Nat.lt_of_not_ge hgt
  have hc := (icbrtNat_spec n).1
  have hp : (n + 1) ^ 3 ≤ (icbrtNat n) ^ 3 := Nat.pow_le_pow_left hle 3
  have hcube : n < (n + 1) ^ 3 := by
    have : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
    linarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
  linarith

private lemma icbrt_shell_le_N_m2 {n : ℕ} (hn : 4 ≤ n) : icbrtNat (n ^ 2 + 2 * n) ≤ n := by
  by_contra hgt
  have hle : n + 1 ≤ icbrtNat (n ^ 2 + 2 * n) := Nat.lt_of_not_ge hgt
  have hc := (icbrtNat_spec (n ^ 2 + 2 * n)).1
  have hp : (n + 1) ^ 3 ≤ (icbrtNat (n ^ 2 + 2 * n)) ^ 3 := Nat.pow_le_pow_left hle 3
  nlinarith

private lemma two_pow_le_icbrtN_m2 {n e m : ℕ} (he : e = 3 * m) (hn : 2 ^ e ≤ n) :
    2 ^ m ≤ icbrtNat n := by
  subst he
  apply le_icbrtNat_of_cube_le
  have h1 : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul]; ring_nf
  linarith

private lemma two_pow_le_icbrt_shell_m2 {n e m k : ℕ} (he : e = 3 * k) (hm : m = 2 * k)
    (hn : 2 ^ e ≤ n) : 2 ^ m ≤ icbrtNat (n ^ 2 + 2 * n) := by
  subst he; subst hm
  apply le_icbrtNat_of_cube_le
  have h1 : (2 ^ (2 * k)) ^ 3 = (2 ^ (3 * k)) ^ 2 := by rw [← pow_mul, ← pow_mul]; ring_nf
  have h2 : (2 ^ (3 * k)) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  linarith

private lemma two_pow_le_sqrt_m2 {n e m : ℕ} (he : e = 2 * m) (hn : 2 ^ e ≤ n) : 2 ^ m ≤ n.sqrt := by
  subst he
  exact Nat.le_sqrt.mpr ((show 2 ^ m * 2 ^ m = 2 ^ (2 * m) by rw [← pow_add, ← two_mul]).trans_le hn)

/-- **Unconditional `R1(24)` Open-Shell Cube-Root Rate (`≤ 11/200`, `N ≥ 2^6609`):** -/
theorem heightRate_r1_24_cbrtU_le (hN : 2 ^ 6609 ≤ N) :
    heightRate (quadPrimes r1_24Accept (icbrtNat (N ^ 2 + 2 * N)) N) ≤ 11 / 200 := by
  have hs : 2 ^ 4406 ≤ icbrtNat (N ^ 2 + 2 * N) :=
    two_pow_le_icbrt_shell_m2 (k := 2203) (by norm_num) (by norm_num) hN
  have h4 : 4 ≤ N := le_trans (four_le_two_pow_m2 (by norm_num)) hN
  have h3 : 3 ≤ icbrtNat (N ^ 2 + 2 * N) := le_trans (three_le_two_pow_m2 (by norm_num)) hs
  have haN : icbrtNat (N ^ 2 + 2 * N) ≤ N := icbrt_shell_le_N_m2 h4
  have hlog : (30533 / 10 : ℝ) ≤ Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) :=
    log_ge_two_pow_m2 hs (by norm_num)
  have hr := heightRate_r1_24Accept_le h3 haN
  have hf := floor_log_ratio_three_halves (le_trans (by norm_num) h3) haN
    (lt_of_le_of_lt (Nat.le_add_right _ _) (icbrtNat_spec (N ^ 2 + 2 * N)).2)
  have hinv : (1 : ℝ) / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) ≤ 10 / 30533 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hlog32 := log_three_halves_le_m2
  have hcomb : (heightRate (quadPrimes r1_24Accept (icbrtNat (N ^ 2 + 2 * N)) N) : ℝ) ≤ 11 / 200 := by
    have h1 : (13 : ℝ) / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) =
        (13 : ℝ) * (1 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ)) := by ring
    have h2 : Real.log 2 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ) ≤
        (23581 / 34020 : ℝ) * (1 / Real.log (icbrtNat (N ^ 2 + 2 * N) : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional `R1(24)` `√N` Rate (`≤ 1/10`, `N ≥ 2^2828`):** -/
theorem heightRate_r1_24_sqrt_le (hN : 2 ^ 2828 ≤ N) :
    heightRate (quadPrimes r1_24Accept N.sqrt N) ≤ 1 / 10 := by
  have hs : 2 ^ 1414 ≤ N.sqrt := two_pow_le_sqrt_m2 (m := 1414) (by norm_num) hN
  have h3 : 3 ≤ N.sqrt := le_trans (three_le_two_pow_m2 (by norm_num)) hs
  have hlog : (9799 / 10 : ℝ) ≤ Real.log (N.sqrt : ℝ) := log_ge_two_pow_m2 hs (by norm_num)
  have hr := heightRate_r1_24Accept_le h3 (Nat.sqrt_le_self N)
  have hf := floor_log_ratio_pow (k := 2) (by norm_num) (le_trans (by norm_num) h3) (Nat.sqrt_le_self N)
    (by rw [sq]; exact Nat.lt_succ_sqrt N)
  have hinv : (1 : ℝ) / Real.log (N.sqrt : ℝ) ≤ 10 / 9799 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hcomb : (heightRate (quadPrimes r1_24Accept N.sqrt N) : ℝ) ≤ 1 / 10 := by
    have h1 : (13 : ℝ) / Real.log (N.sqrt : ℝ) = (13 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by ring
    have h2 : Real.log 2 / Real.log (N.sqrt : ℝ) ≤ (23581 / 34020 : ℝ) * (1 / Real.log (N.sqrt : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    norm_num at hf
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

/-- **Unconditional Parity-Free `s = 3.00` `R1(24)` Rate at `b = icbrtNat N` (`≤ 3/20`, `N ≥ 2^4476`):** -/
theorem heightRate_r1_24_cbrtN_le (hN : 2 ^ 4476 ≤ N) :
    heightRate (quadPrimes r1_24Accept (icbrtNat N) N) ≤ 3 / 20 := by
  have hs : 2 ^ 1492 ≤ icbrtNat N := two_pow_le_icbrtN_m2 (m := 1492) (by norm_num) hN
  have h3 : 3 ≤ icbrtNat N := le_trans (three_le_two_pow_m2 (by norm_num)) hs
  have haN : icbrtNat N ≤ N := icbrt_le_self_m2
  have hlog : (10339 / 10 : ℝ) ≤ Real.log (icbrtNat N : ℝ) := log_ge_two_pow_m2 hs (by norm_num)
  have hr := heightRate_r1_24Accept_le h3 haN
  have hf := floor_log_ratio_pow (k := 3) (by norm_num) (le_trans (by norm_num) h3) haN (icbrtNat_spec N).2
  have hinv : (1 : ℝ) / Real.log (icbrtNat N : ℝ) ≤ 10 / 10339 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlog2 := log_two_atanh_threeTerm_sandwich.2
  have hlog3 := log_three_sandwich.2
  have hcomb : (heightRate (quadPrimes r1_24Accept (icbrtNat N) N) : ℝ) ≤ 3 / 20 := by
    have h1 : (13 : ℝ) / Real.log (icbrtNat N : ℝ) = (13 : ℝ) * (1 / Real.log (icbrtNat N : ℝ)) := by ring
    have h2 : Real.log 2 / Real.log (icbrtNat N : ℝ) ≤
        (23581 / 34020 : ℝ) * (1 / Real.log (icbrtNat N : ℝ)) := by
      rw [div_eq_mul_inv, one_div]; exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    norm_num at hf
    linarith
  exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcomb)

private lemma shell_prime_of_flat_rate_m2 {ρ₀ : ℚ} (hρ₀ : 0 < ρ₀)
    (hn : 1 < N) (hm : 0 < quadCount r1_24Accept N b) (hb : b ≤ N)
    (hrho : heightRate (quadPrimes r1_24Accept b N) ≤ ρ₀)
    (he : quadFlatEnergy r1_24Accept N b N < 1 / ρ₀) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_of_quadFlatEnergy_lt_inv_rho r1_24Accept hn hm hb
  have he_nn : 0 ≤ quadFlatEnergy r1_24Accept N b N := by
    unfold quadFlatEnergy quadFlatBandEnergy
    exact div_nonneg (Finset.sum_nonneg fun p _ => by positivity) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hrho he_nn
  have hlt : ρ₀ * quadFlatEnergy r1_24Accept N b N < 1 := by
    calc ρ₀ * quadFlatEnergy r1_24Accept N b N
        < ρ₀ * (1 / ρ₀) := mul_lt_mul_of_pos_left he hρ₀
      _ = 1 := mul_one_div_cancel hρ₀.ne'
  exact lt_of_le_of_lt hmul hlt

/-- **CROWN HEADLINE 2A — Unconditional All-`N ≥ 2^6609` Order-8 `R1(24)` Adaptive `1,649.20` Wall (ZERO `hrho`!):**
Exact **`2×` `824.60`** and **`33.6×` Astra's original `49.024` wall**! -/
theorem legendre_prime_of_quadEnergy_lt_1649_r1_24_unconditional
    (hN : 2 ^ 6609 ≤ N)
    (hm : 0 < quadCount r1_24Accept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadEnergy r1_24Accept N (icbrtNat (N ^ 2 + 2 * N)) N < 16492 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos r1_24Accept (lt_of_lt_of_le (one_lt_two_pow_m2 (by norm_num)) hN)
  by_contra h0
  have hzero : quadCount r1_24Accept N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hpar := quad_prime_free_wall_parametric_allM r1_24Accept hm
    (icbrt_shell_le_N_m2 (le_trans (four_le_two_pow_m2 (by norm_num)) hN)) hzero
    (rho0 := (11 / 200 : ℚ)) (by norm_num) (heightRate_r1_24_cbrtU_le hN)
  linarith

/-- **Unconditional All-`N ≥ 2^6609` Order-8 `R1(24)` Adaptive `1,699.44` Wall for `M ≥ 100` (ZERO `hrho`!):** -/
theorem legendre_prime_of_quadEnergy_lt_1699_r1_24_ge100_unconditional
    (hN : 2 ^ 6609 ≤ N)
    (hm : 100 ≤ quadCount r1_24Accept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadEnergy r1_24Accept N (icbrtNat (N ^ 2 + 2 * N)) N < 169944 / 100) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos r1_24Accept (lt_of_lt_of_le (one_lt_two_pow_m2 (by norm_num)) hN)
  by_contra h0
  have hzero : quadCount r1_24Accept N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hpar := quad_prime_free_wall_parametric_ge100 r1_24Accept hm
    (icbrt_shell_le_N_m2 (le_trans (four_le_two_pow_m2 (by norm_num)) hN)) hzero
    (rho0 := (11 / 200 : ℚ)) (by norm_num) (heightRate_r1_24_cbrtU_le hN)
  linarith

/-- **HEADLINE 2B — Unconditional All-`N ≥ 2^6609` `R1(24)` Fixed-`M` `200/11 ≈ 18.182` Wall (ZERO `r_p`, ZERO `hrho`!):** -/
theorem legendre_prime_of_quadFlatEnergy_lt_r1_24_cbrtU_unconditional
    (hN : 2 ^ 6609 ≤ N)
    (hm : 0 < quadCount r1_24Accept N (icbrtNat (N ^ 2 + 2 * N)))
    (he : quadFlatEnergy r1_24Accept N (icbrtNat (N ^ 2 + 2 * N)) N < 200 / 11) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  shell_prime_of_flat_rate_m2 (ρ₀ := 11 / 200) (by norm_num)
    (lt_of_lt_of_le (one_lt_two_pow_m2 (by norm_num)) hN) hm
    (icbrt_shell_le_N_m2 (le_trans (four_le_two_pow_m2 (by norm_num)) hN))
    (heightRate_r1_24_cbrtU_le hN) (by simpa using he)

/-- **HEADLINE 2C — Unconditional All-`N ≥ 2^2828` `R1(24) @ √N` Adaptive `907.06` & Fixed-`M` `10` Walls:** -/
theorem legendre_prime_of_quadEnergy_lt_907_r1_24_sqrt_unconditional
    (hN : 2 ^ 2828 ≤ N)
    (hm : 0 < quadCount r1_24Accept N N.sqrt)
    (he : quadEnergy r1_24Accept N N.sqrt N < 90706 / 100) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos r1_24Accept (lt_of_lt_of_le (one_lt_two_pow_m2 (by norm_num)) hN)
  by_contra h0
  have hzero : quadCount r1_24Accept N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hpar := quad_prime_free_wall_parametric_allM r1_24Accept hm (Nat.sqrt_le_self N) hzero
    (rho0 := (1 / 10 : ℚ)) (by norm_num) (heightRate_r1_24_sqrt_le hN)
  linarith

theorem legendre_prime_of_quadFlatEnergy_lt_r1_24_sqrt_unconditional
    (hN : 2 ^ 2828 ≤ N)
    (hm : 0 < quadCount r1_24Accept N N.sqrt)
    (he : quadFlatEnergy r1_24Accept N N.sqrt N < 10) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  shell_prime_of_flat_rate_m2 (ρ₀ := 1 / 10) (by norm_num)
    (lt_of_lt_of_le (one_lt_two_pow_m2 (by norm_num)) hN) hm (Nat.sqrt_le_self N)
    (heightRate_r1_24_sqrt_le hN) (by simpa using he)

/-- **HEADLINE 2D — Unconditional Parity-Free `s = 3.00` `R1(24) @ icbrtNat N` (`N ≥ 2^4476`) Adaptive `604.70`, Fixed-`M` `20/3`, & Exact Species Dyadic Support Fusion:** -/
theorem legendre_prime_of_quadEnergy_lt_604_r1_24_cbrtN_unconditional
    (hN : 2 ^ 4476 ≤ N)
    (hm : 0 < quadCount r1_24Accept N (icbrtNat N))
    (he : quadEnergy r1_24Accept N (icbrtNat N) N < 6047 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos r1_24Accept (lt_of_lt_of_le (one_lt_two_pow_m2 (by norm_num)) hN)
  by_contra h0
  have hzero : quadCount r1_24Accept N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hpar := quad_prime_free_wall_parametric_allM r1_24Accept hm icbrt_le_self_m2 hzero
    (rho0 := (3 / 20 : ℚ)) (by norm_num) (heightRate_r1_24_cbrtN_le hN)
  linarith

theorem legendre_prime_of_quadFlatEnergy_lt_r1_24_cbrtN_unconditional
    (hN : 2 ^ 4476 ≤ N)
    (hm : 0 < quadCount r1_24Accept N (icbrtNat N))
    (he : quadFlatEnergy r1_24Accept N (icbrtNat N) N < 20 / 3) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  shell_prime_of_flat_rate_m2 (ρ₀ := 3 / 20) (by norm_num)
    (lt_of_lt_of_le (one_lt_two_pow_m2 (by norm_num)) hN) hm icbrt_le_self_m2
    (heightRate_r1_24_cbrtN_le hN) (by simpa using he)

theorem legendre_prime_of_dyadic_floor_and_flat_wall_r1_24_cbrtN_unconditional {j : ℕ}
    (hN : 2 ^ 4476 ≤ N)
    (hdyadic : 0 < (3 * (2 : ℤ) ^ j - 1) *
        (∑ x ∈ quadCarrier r1_24Accept N (icbrtNat N), (splitFullCount r1_24Accept x : ℤ)) -
        2 * (∑ x ∈ quadCarrier r1_24Accept N (icbrtNat N),
          ((splitFullCount r1_24Accept x * (splitFullCount r1_24Accept x - 1) / 2 : ℕ) : ℤ)))
    (he : quadFlatEnergy r1_24Accept N (icbrtNat N) N < 20 / 3) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  have hN1 : 1 ≤ N := le_trans (one_lt_two_pow_m2 (by norm_num)).le hN
  have hfl := exact_species_dyadic_support_floor r1_24Accept (N := N) (b := icbrtNat N) hN1 j
  have hpos_mul : (0 : ℤ) < (2 * ((2 : ℤ) ^ j) ^ 2) * (quadCount r1_24Accept N (icbrtNat N) : ℤ) :=
    lt_of_lt_of_le hdyadic hfl
  have hm : 0 < quadCount r1_24Accept N (icbrtNat N) := by
    have hcoeff : (0 : ℤ) < 2 * ((2 : ℤ) ^ j) ^ 2 := by positivity
    have hM_pos_Z : (0 : ℤ) < (quadCount r1_24Accept N (icbrtNat N) : ℤ) :=
      pos_of_mul_pos_right hpos_mul hcoeff.le
    exact_mod_cast hM_pos_Z
  exact legendre_prime_of_quadFlatEnergy_lt_r1_24_cbrtN_unconditional hN hm he

end
end ExactFlickerTheorem.RiemannHypothesis.Research.LegendreOrder8R1Mod24UnconditionalWallBridge
