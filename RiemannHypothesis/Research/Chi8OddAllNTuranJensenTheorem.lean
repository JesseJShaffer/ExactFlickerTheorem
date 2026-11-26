module

public import RiemannHypothesis.Research.DirichletMultiCharTuranTheorems

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi8OddAllNTuranJensenTheorem

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedExtraNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranTailAndMono
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranBoxEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems

@[expose] public section

/-!
# `GRH21-A`: Unconditional ALL-`n` (`∀ n : ℕ`) Degree-2 Turán & Jensen Hyperbolicity for `L(s, χ_{-8})`

Turns our formal counterexample guardrail **`RH-GUARD-13`** (`d = -8`, where `(log Φ_{χ_{-8}})''(0) > 0`
breaks global log-concavity and `(log Φ_{χ_{-8}})''''` changes sign on `(0.27, 0.52)`) into our
**7th unconditional all-`n` (`∀ n : ℕ`) degree-2 Turán–Jensen `L`-function** — via a **100% pure
analytic, zero-finite-prefix** proof!

**Key Discovery:** Even though `L''(0) ≈ +0.8946 > 0` and `L''''(u)` briefly turns positive around
`u ≈ 0.35`, the **third log-derivative satisfies `L'''(u) ≤ 0` globally for ALL `u ≥ 0`**:
1. On `0 ≤ u ≤ u_split` (`π/8 ≤ x(u) ≤ 1/2`): `L''''(u) ≤ -10 < 0` uniformly, and `L'''(0) = 0`
   by evenness of `Φ`, so `L'''(u) ≤ 0`.
2. On `u ≥ u_split` (`x(u) ≥ 1/2`): `L'''(u) ≤ -0.48 < 0` directly (`1/2 ≤ x ≤ 1`) and
   `L'''(u) ≤ -3.6 < 0` directly (`x ≥ 1`).
Hence `L''` is globally antitone on `[0, ∞)`, so `u * L''(u) ≤ L'(u)` for all `u > 0` (the positive
offset `L''(0) > 0` cancels out identically!), making `-Φ'(u)/(u * Φ(u)) = -L'(u)/u` globally
monotone increasing on `(0, ∞)` and discharging `∀ n : ℕ` degree-2 Turán–Jensen hyperbolicity via
`turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone`!
-/

-- ============================================================================
-- SECTION 1: ELEMENTARY EXPONENTIAL & POLYNOMIAL-EXPONENTIAL MONOTONICITY HELPERS
-- ============================================================================

private theorem exp_neg_le_of_pt5' {m xN eHi : ℕ} (hxN : xN ≤ 200000)
    (he : (expNegPt5 xN).2 = eHi) {z b : ℝ}
    (hz : (m : ℝ) * ((xN : ℝ) / 100000) ≤ z)
    (hb : ((eHi : ℝ) / 100000) ^ m ≤ b) :
    Real.exp (-z) ≤ b := by
  have h1 : Real.exp (-z) ≤ Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) = (Real.exp (-((xN : ℝ) / 100000))) ^ m := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hpt : Real.exp (-((xN : ℝ) / 100000)) ≤ (eHi : ℝ) / 100000 := he ▸ (expNegPt5_sound hxN).2
  exact h1.trans (h2 ▸ (pow_le_pow_left₀ (Real.exp_pos _).le hpt m).trans hb)

private theorem exp_neg4_bounds :
    (183 / 10000 : ℝ) ≤ Real.exp (-4) ∧ Real.exp (-4) ≤ 184 / 10000 ∧ Real.exp (-8) ≤ 34 / 100000 := by
  have hlo : (183 / 10000 : ℝ) ≤ Real.exp (-4) := by
    have he1 : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 ≤ (27183 / 10000 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
    rw [Real.exp_neg]
    exact (by norm_num : (183 / 10000 : ℝ) ≤ ((27183 / 10000 : ℝ) ^ 4)⁻¹).trans
      (inv_anti₀ (Real.exp_pos 4) he4)
  have hhi : Real.exp (-4) ≤ 184 / 10000 := by
    have he4 : (738 / 100 : ℝ) ^ 2 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = (2 : ℕ) * (2 : ℝ) by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) exp_two_ge_738 2
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) he4).trans (by norm_num)
  have h8 : Real.exp (-8) ≤ 34 / 100000 := by
    have hsq : Real.exp (-8) = (Real.exp (-4)) ^ 2 := by
      rw [show (-8 : ℝ) = (2 : ℕ) * (-4 : ℝ) by norm_num, Real.exp_natCast_mul]
    rw [hsq]; exact (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2).trans (by norm_num)
  exact ⟨hlo, hhi, h8⟩

private theorem id_mul_exp_neg_antitone {a z : ℝ} (ha : 1 ≤ a) (haz : a ≤ z) :
    z * Real.exp (-z) ≤ a * Real.exp (-a) := by
  simpa [pow_one] using pow_mul_exp_neg_antitone 1 (by simpa using ha) haz

/-- `(z^2 - z) * exp(-z)` is antitone on `[3, ∞)` because its derivative is `-(z^2 - 3z + 1) e^{-z} ≤ 0`. -/
private theorem sq_sub_id_mul_exp_neg_antitone {a z : ℝ} (ha : 3 ≤ a) (haz : a ≤ z) :
    (z ^ 2 - z) * Real.exp (-z) ≤ (a ^ 2 - a) * Real.exp (-a) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s ^ 2 - s) * Real.exp (-s))
      (-(t ^ 2 - 3 * t + 1) * Real.exp (-t)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - s) (2 * t - 1) t :=
      ((hasDerivAt_pow 2 t).congr_deriv (by ring)).sub (hasDerivAt_id t)
    refine (h1.mul (hasDerivAt_neg t).exp).congr_deriv ?_; ring
  have hanti : AntitoneOn (fun s : ℝ => (s ^ 2 - s) * Real.exp (-s)) (Set.Ici a) :=
    antitoneOn_of_deriv_nonpos (convex_Ici a)
      (continuousOn_of_forall_continuousAt fun t _ => (hd t).continuousAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have hta : a ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        rw [(hd t).deriv]
        have hq : 0 ≤ t ^ 2 - 3 * t + 1 := by nlinarith only [ha, hta]
        nlinarith only [hq, Real.exp_pos (-t)]
  exact hanti le_rfl haz haz

/-- Helper: exact `charRSeries 8 χZ .odd1 j u` split into `n = 3`, `n = 5`, and tail `k ≥ 5` (`n ≥ 7`). -/
private theorem chi8Odd_RSeries_split5 {u : ℝ} (hu : -(1 / 10 : ℝ) < u) (j : ℕ) :
    let χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
    charRSeries 8 χZ .odd1 j u =
      charRTerm 8 χZ .odd1 j 1 u + charRTerm 8 χZ .odd1 j 3 u +
        ∑' m : ℕ, charRTerm 8 χZ .odd1 j (m + 5) u := by
  dsimp only
  have hlift : IsRealCharLift 8 char8OddC (fun m => ZMod.χ₈' (m : ZMod 8)) :=
    certified_tierA_seven_fundamental_discriminants.2.2.2.1.2.2.2.1
  rw [charRSeries_split_prefix (by norm_num) hlift .odd1 j 5 hu]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : charRTerm 8 (fun m => ZMod.χ₈' (m : ZMod 8)) .odd1 j 0 u = 0 := by
    unfold charRTerm; dsimp only; rw [show ZMod.χ₈' (((0 + 2 : ℕ) : ℤ) : ZMod 8) = 0 from rfl]; simp
  have h2 : charRTerm 8 (fun m => ZMod.χ₈' (m : ZMod 8)) .odd1 j 2 u = 0 := by
    unfold charRTerm; dsimp only; rw [show ZMod.χ₈' (((2 + 2 : ℕ) : ℤ) : ZMod 8) = 0 from rfl]; simp
  have h4 : charRTerm 8 (fun m => ZMod.χ₈' (m : ZMod 8)) .odd1 j 4 u = 0 := by
    unfold charRTerm; dsimp only; rw [show ZMod.χ₈' (((4 + 2 : ℕ) : ℤ) : ZMod 8) = 0 from rfl]; simp
  rw [h0, h2, h4]; ring

/-- Helper: explicit formulas for the `k = 1` (`n = 3`) and `k = 3` (`n = 5`) terms of `χ_{-8}`. -/
private theorem chi8Odd_t3_t5_formulas (u : ℝ) :
    let χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
    let z1 := 8 * charXVar 8 u
    let z3 := 24 * charXVar 8 u
    charRTerm 8 χZ .odd1 0 1 u = 3 * Real.exp (-z1) ∧
    charRTerm 8 χZ .odd1 1 1 u = -6 * z1 * Real.exp (-z1) ∧
    charRTerm 8 χZ .odd1 2 1 u = 12 * (z1 ^ 2 - z1) * Real.exp (-z1) ∧
    charRTerm 8 χZ .odd1 3 1 u = -24 * z1 * (z1 ^ 2 - 3 * z1 + 1) * Real.exp (-z1) ∧
    charRTerm 8 χZ .odd1 4 1 u = 48 * z1 * (z1 ^ 3 - 6 * z1 ^ 2 + 7 * z1 - 1) * Real.exp (-z1) ∧
    charRTerm 8 χZ .odd1 0 3 u = -5 * Real.exp (-z3) ∧
    charRTerm 8 χZ .odd1 1 3 u = 10 * z3 * Real.exp (-z3) ∧
    charRTerm 8 χZ .odd1 2 3 u = -20 * (z3 ^ 2 - z3) * Real.exp (-z3) ∧
    charRTerm 8 χZ .odd1 3 3 u = 40 * z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) ∧
    charRTerm 8 χZ .odd1 4 3 u = -80 * z3 * (z3 ^ 3 - 6 * z3 ^ 2 + 7 * z3 - 1) * Real.exp (-z3) := by
  dsimp only
  have ha1 : charAShift 1 = 8 := by unfold charAShift; norm_num
  have ha3 : charAShift 3 = 24 := by unfold charAShift; norm_num
  have hc3 : ZMod.χ₈' (((1 + 2 : ℕ) : ℤ) : ZMod 8) = 1 := rfl
  have hc5 : ZMod.χ₈' (((3 + 2 : ℕ) : ℤ) : ZMod 8) = -1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha1, hc3]; push_cast; ring
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha1, hc3]; push_cast; ring
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha1, hc3]; push_cast; ring
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha1, hc3]; push_cast; ring
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha1, hc3]; push_cast; ring
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha3, hc5]; push_cast; ring
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha3, hc5]; push_cast; ring
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha3, hc5]; push_cast; ring
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha3, hc5]; push_cast; ring
  · unfold charRTerm charWeight; dsimp only; simp only [polyaEPoly]; rw [ha3, hc5]; push_cast; ring

/-- Exact 5-tuple tail bound (`K = 5`, `a_5 = 48`) for `χ_{-8}` valid for ALL `u ≥ 0`. -/
private theorem chi8Odd_tail5_all {u : ℝ} (hu : 0 ≤ u) :
    let χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
    |∑' m : ℕ, charRTerm 8 χZ .odd1 0 (m + 5) u| ≤ 1 / 100000 ∧
    |∑' m : ℕ, charRTerm 8 χZ .odd1 1 (m + 5) u| ≤ 1 / 10000 ∧
    |∑' m : ℕ, charRTerm 8 χZ .odd1 2 (m + 5) u| ≤ 1 / 1000 ∧
    |∑' m : ℕ, charRTerm 8 χZ .odd1 3 (m + 5) u| ≤ 1 / 20 ∧
    |∑' m : ℕ, charRTerm 8 χZ .odd1 4 (m + 5) u| ≤ 1 / 2 := by
  dsimp only
  have hlift : IsRealCharLift 8 char8OddC (fun m => ZMod.χ₈' (m : ZMod 8)) :=
    certified_tierA_seven_fundamental_discriminants.2.2.2.1.2.2.2.1
  have ha5 : charAShift 5 = 48 := by unfold charAShift; norm_num
  have hx : (392 / 1000 : ℝ) ≤ charXVar 8 u := by
    unfold charXVar; nlinarith only [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  have hq : Real.exp (-(((2 * 5 + 5 : ℕ) : ℝ) * (392 / 1000 : ℝ) / 4)) ≤ 1 / 4 :=
    exp_neg_le_of_pt5' (m := 1) (xN := 147000) (eHi := 22994) (by norm_num) rfl (by norm_num) (by norm_num)
  have hez : Real.exp (-(charAShift 5 * (392 / 1000 : ℝ))) ≤ 1 / 140000000 :=
    exp_neg_le_of_pt5' (m := 12) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by rw [ha5]; norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (char_tail_abs_le (by norm_num) hlift .odd1 0 5 0 (B := 1) (xmin := 392 / 1000) (ez0 := 1 / 140000000) (q := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun z hz => by simpa using polyaEPoly_abs_le_Bd 0 hz) (by rw [ha5]; norm_num) hez hq (by linarith) hx).trans
      (by rw [ha5]; norm_num)
  · exact (char_tail_abs_le (by norm_num) hlift .odd1 1 5 1 (B := 2) (xmin := 392 / 1000) (ez0 := 1 / 140000000) (q := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun z hz => by simpa using polyaEPoly_abs_le_Bd 1 hz) (by rw [ha5]; norm_num) hez hq (by linarith) hx).trans
      (by rw [ha5]; norm_num)
  · exact (char_tail_abs_le (by norm_num) hlift .odd1 2 5 2 (B := 4) (xmin := 392 / 1000) (ez0 := 1 / 140000000) (q := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun z hz => by have := polyaEPoly_abs_le_Bd 2 hz; norm_num at this; exact this) (by rw [ha5]; norm_num) hez hq (by linarith) hx).trans
      (by rw [ha5]; norm_num)
  · exact (char_tail_abs_le (by norm_num) hlift .odd1 3 5 3 (B := 8) (xmin := 392 / 1000) (ez0 := 1 / 140000000) (q := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun z hz => by have := polyaEPoly_abs_le_Bd 3 hz; norm_num at this; exact this) (by rw [ha5]; norm_num) hez hq (by linarith) hx).trans
      (by rw [ha5]; norm_num)
  · exact (char_tail_abs_le (by norm_num) hlift .odd1 4 5 4 (B := 16) (xmin := 392 / 1000) (ez0 := 1 / 140000000) (q := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun z hz => by have := polyaEPoly_abs_le_Bd 4 hz; norm_num at this; exact this) (by rw [ha5]; norm_num) hez hq (by linarith) hx).trans
      (by rw [ha5]; norm_num)

-- ============================================================================
-- SECTION 2: THREE-REGIME SIGN PROOF OF `L'''' ≤ 0` (`x ≤ 1/2`) & `L''' ≤ 0` (`x ≥ 1/2`)
-- ============================================================================

/-- **Regime 1 (`u ≥ 0, charXVar 8 u ≤ 1/2`):** `L''''(u) = -16 x + charLog1RDeriv4 ≤ 0`. -/
private theorem chi8Odd_L4_nonpos_of_x_le_half {u : ℝ} (hu : 0 ≤ u) (hx_le : charXVar 8 u ≤ 1 / 2) :
    let χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8);
    -16 * charXVar 8 u + charLog1RDeriv4 8 χZ .odd1 u ≤ 0 := by
  dsimp only
  set χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
  set x := charXVar 8 u
  set z1 := 8 * x
  set z3 := 24 * x
  have hx_ge : (392 / 1000 : ℝ) ≤ x := by
    dsimp only [x]; unfold charXVar; nlinarith only [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
  have hz1_ge : (3136 / 1000 : ℝ) ≤ z1 := by dsimp only [z1]; linarith only [hx_ge]
  have hz1_le : z1 ≤ 4 := by dsimp only [z1]; linarith only [hx_le]
  have hz3_ge : (9408 / 1000 : ℝ) ≤ z3 := by dsimp only [z3]; linarith only [hx_ge]
  have he4 := exp_neg4_bounds
  have hez1_lo : (183 / 10000 : ℝ) ≤ Real.exp (-z1) := he4.1.trans (Real.exp_le_exp.mpr (by linarith only [hz1_le]))
  have hez1_hi : Real.exp (-z1) ≤ 435 / 10000 :=
    exp_neg_le_of_pt5' (m := 2) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by linarith only [hz1_ge]) (by norm_num)
  have hez3_hi : Real.exp (-z3) ≤ 1 / 12000 :=
    exp_neg_le_of_pt5' (m := 6) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by linarith only [hz3_ge]) (by norm_num)
  have he_p1 : Real.exp (-(3136 / 1000 : ℝ)) ≤ 435 / 10000 :=
    exp_neg_le_of_pt5' (m := 2) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by norm_num) (by norm_num)
  have he_p3 : Real.exp (-(9408 / 1000 : ℝ)) ≤ 1 / 12000 :=
    exp_neg_le_of_pt5' (m := 6) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by norm_num) (by norm_num)
  obtain ⟨ht0, ht1, ht2, ht3, ht4⟩ := chi8Odd_tail5_all hu
  obtain ⟨hf01, hf11, hf21, hf31, hf41, hf03, hf13, hf23, hf33, hf43⟩ := chi8Odd_t3_t5_formulas u
  have hs := chi8Odd_RSeries_split5 (u := u) (by linarith only [hu])
  set R0 := charRSeries 8 χZ .odd1 0 u
  set R1 := charRSeries 8 χZ .odd1 1 u
  set R2 := charRSeries 8 χZ .odd1 2 u
  set R3 := charRSeries 8 χZ .odd1 3 u
  set R4 := charRSeries 8 χZ .odd1 4 u
  have hR0_lo : (5 / 100 : ℝ) ≤ R0 := by
    have h0 : R0 = 3 * Real.exp (-z1) + (-5 * Real.exp (-z3)) + ∑' m : ℕ, charRTerm 8 χZ .odd1 0 (m + 5) u := by
      dsimp only [R0]; rw [hs 0, hf01, hf03]
    linarith only [h0, (abs_le.mp ht0).1, hez1_lo, hez3_hi]
  have hR0_hi : R0 ≤ 14 / 100 := by
    have h0 : R0 = 3 * Real.exp (-z1) + (-5 * Real.exp (-z3)) + ∑' m : ℕ, charRTerm 8 χZ .odd1 0 (m + 5) u := by
      dsimp only [R0]; rw [hs 0, hf01, hf03]
    linarith only [h0, (abs_le.mp ht0).2, hez1_hi, Real.exp_pos (-z3)]
  have hz1e_hi : z1 * Real.exp (-z1) ≤ (3136 / 1000 : ℝ) * (435 / 10000 : ℝ) :=
    (id_mul_exp_neg_antitone (by norm_num) hz1_ge).trans (by nlinarith only [he_p1])
  have hz1e_lo : (4 : ℝ) * (183 / 10000 : ℝ) ≤ z1 * Real.exp (-z1) :=
    (by nlinarith only [he4.1] : (4 : ℝ) * (183 / 10000 : ℝ) ≤ 4 * Real.exp (-4)).trans
      (id_mul_exp_neg_antitone (by linarith only [hz1_ge]) hz1_le)
  have hz3e_hi : z3 * Real.exp (-z3) ≤ (9408 / 1000 : ℝ) * (1 / 12000 : ℝ) :=
    (id_mul_exp_neg_antitone (by norm_num) hz3_ge).trans (by nlinarith only [he_p3])
  have hR1_lo : -(82 / 100 : ℝ) ≤ R1 := by
    have h1 : R1 = -6 * z1 * Real.exp (-z1) + 10 * z3 * Real.exp (-z3) + ∑' m : ℕ, charRTerm 8 χZ .odd1 1 (m + 5) u := by
      dsimp only [R1]; rw [hs 1, hf11, hf13]
    have hpos3 : 0 ≤ 10 * z3 * Real.exp (-z3) := by positivity
    linarith only [h1, (abs_le.mp ht1).1, hz1e_hi, hpos3]
  have hR1_hi : R1 ≤ 0 := by
    have h1 : R1 = -6 * z1 * Real.exp (-z1) + 10 * z3 * Real.exp (-z3) + ∑' m : ℕ, charRTerm 8 χZ .odd1 1 (m + 5) u := by
      dsimp only [R1]; rw [hs 1, hf11, hf13]
    linarith only [h1, (abs_le.mp ht1).2, hz1e_lo, hz3e_hi]
  have hz3sq_hi : z3 ^ 2 * Real.exp (-z3) ≤ (9408 / 1000 : ℝ) ^ 2 * (1 / 12000 : ℝ) :=
    (pow_mul_exp_neg_antitone 2 (by norm_num) hz3_ge).trans (by nlinarith only [he_p3])
  have hR2_lo : (247 / 100 : ℝ) ≤ R2 := by
    have h2 : R2 = 12 * (z1 ^ 2 - z1) * Real.exp (-z1) + -20 * (z3 ^ 2 - z3) * Real.exp (-z3) +
        ∑' m : ℕ, charRTerm 8 χZ .odd1 2 (m + 5) u := by dsimp only [R2]; rw [hs 2, hf21, hf23]
    have ha : (4 ^ 2 - 4 : ℝ) * Real.exp (-4) ≤ (z1 ^ 2 - z1) * Real.exp (-z1) :=
      sq_sub_id_mul_exp_neg_antitone (by linarith only [hz1_ge]) hz1_le
    have h3 : (z3 ^ 2 - z3) * Real.exp (-z3) ≤ z3 ^ 2 * Real.exp (-z3) := by
      nlinarith only [hz3_ge, Real.exp_pos (-z3)]
    linarith only [h2, (abs_le.mp ht2).1, ha, h3, hz3sq_hi, he4.1]
  have hR2_hi : R2 ≤ 351 / 100 := by
    have h2 : R2 = 12 * (z1 ^ 2 - z1) * Real.exp (-z1) + -20 * (z3 ^ 2 - z3) * Real.exp (-z3) +
        ∑' m : ℕ, charRTerm 8 χZ .odd1 2 (m + 5) u := by dsimp only [R2]; rw [hs 2, hf21, hf23]
    have ha : (z1 ^ 2 - z1) * Real.exp (-z1) ≤ ((3136 / 1000 : ℝ) ^ 2 - 3136 / 1000) * Real.exp (-(3136 / 1000 : ℝ)) :=
      sq_sub_id_mul_exp_neg_antitone (by norm_num) hz1_ge
    have h3 : 0 ≤ (z3 ^ 2 - z3) * Real.exp (-z3) :=
      mul_nonneg (by nlinarith only [hz3_ge]) (Real.exp_pos _).le
    nlinarith only [h2, (abs_le.mp ht2).2, ha, he_p1, h3]
  have hR3_le : R3 ≤ 0 := by
    have h3e : R3 = -24 * z1 * (z1 ^ 2 - 3 * z1 + 1) * Real.exp (-z1) +
        40 * z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) +
        ∑' m : ℕ, charRTerm 8 χZ .odd1 3 (m + 5) u := by dsimp only [R3]; rw [hs 3, hf31, hf33]
    have hq1 : (1 / 7 : ℝ) * z1 ^ 2 ≤ z1 ^ 2 - 3 * z1 + 1 := by nlinarith only [hz1_ge]
    have hpos1 : 0 ≤ z1 * Real.exp (-z1) := by positivity
    have ht1_le : -24 * z1 * (z1 ^ 2 - 3 * z1 + 1) * Real.exp (-z1) ≤ -(24 / 7 : ℝ) * (z1 ^ 3 * Real.exp (-z1)) := by
      have hm := mul_le_mul_of_nonneg_right hq1 hpos1; linarith only [hm]
    have hq3 : z3 ^ 2 - 3 * z3 + 1 ≤ z3 ^ 2 := by nlinarith only [hz3_ge]
    have he3_eq : Real.exp (-z3) = Real.exp (-(2 * z1)) * Real.exp (-z1) := by
      rw [← Real.exp_add]; congr 1; dsimp only [z1, z3]; ring
    have he2z1 : Real.exp (-(2 * z1)) ≤ (435 / 10000 : ℝ) ^ 2 := by
      rw [show -(2 * z1) = (2 : ℕ) * (-z1) by push_cast; ring, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hez1_hi 2
    have hpos3 : 0 ≤ z1 ^ 3 * Real.exp (-z1) := by positivity
    have ht3_le : 40 * z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) ≤ (21 / 10 : ℝ) * (z1 ^ 3 * Real.exp (-z1)) := by
      have h1 : 40 * z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) ≤ 40 * z3 ^ 3 * Real.exp (-z3) := by
        have hp : 0 ≤ 40 * z3 * Real.exp (-z3) := by positivity
        have hm := mul_le_mul_of_nonneg_left hq3 hp; linarith only [hm]
      have hz3_eq : z3 = 3 * z1 := by dsimp only [z1, z3]; ring
      have h2 : 40 * z3 ^ 3 * Real.exp (-z3) = 1080 * (Real.exp (-(2 * z1)) * (z1 ^ 3 * Real.exp (-z1))) := by
        rw [he3_eq, hz3_eq]; ring
      have hm := mul_le_mul_of_nonneg_right he2z1 hpos3
      linarith only [h1, h2, hm, hpos3]
    have hz1cube_lo : (64 : ℝ) * (183 / 10000 : ℝ) ≤ z1 ^ 3 * Real.exp (-z1) := by
      have h1 := pow_mul_exp_neg_antitone 3 (by norm_num; linarith only [hz1_ge]) hz1_le
      nlinarith only [h1, he4.1]
    linarith only [h3e, (abs_le.mp ht3).2, ht1_le, ht3_le, hz1cube_lo]
  have hR4_le : R4 ≤ -17 := by
    have h4e : R4 = 48 * z1 * (z1 ^ 3 - 6 * z1 ^ 2 + 7 * z1 - 1) * Real.exp (-z1) +
        -80 * z3 * (z3 ^ 3 - 6 * z3 ^ 2 + 7 * z3 - 1) * Real.exp (-z3) +
        ∑' m : ℕ, charRTerm 8 χZ .odd1 4 (m + 5) u := by dsimp only [R4]; rw [hs 4, hf41, hf43]
    have hp4_1 : z1 ^ 3 - 6 * z1 ^ 2 + 7 * z1 - 1 ≤ -5 := by
      have hid : z1 ^ 3 - 6 * z1 ^ 2 + 7 * z1 - 1 = (z1 - 3) * (z1 - 4) * (z1 + 1) + 2 * z1 - 13 := by ring
      have hprod : (z1 - 3) * (z1 - 4) * (z1 + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [hz1_ge, hz1_le]) (by linarith only [hz1_ge])
      linarith only [hid, hprod, hz1_le]
    have hpos1 : 0 ≤ 48 * (z1 * Real.exp (-z1)) := by positivity
    have ht1_le : 48 * z1 * (z1 ^ 3 - 6 * z1 ^ 2 + 7 * z1 - 1) * Real.exp (-z1) ≤ -240 * (z1 * Real.exp (-z1)) := by
      have hm := mul_le_mul_of_nonneg_left hp4_1 hpos1; linarith only [hm]
    have hp4_3 : 0 ≤ z3 ^ 3 - 6 * z3 ^ 2 + 7 * z3 - 1 := by
      have hsq : 0 ≤ z3 ^ 2 * (z3 - 6) := by nlinarith only [hz3_ge]
      linarith only [hsq, hz3_ge]
    have ht3_le : -80 * z3 * (z3 ^ 3 - 6 * z3 ^ 2 + 7 * z3 - 1) * Real.exp (-z3) ≤ 0 := by
      have hp : 0 ≤ 80 * z3 * Real.exp (-z3) := by positivity
      have hm := mul_nonneg hp hp4_3; linarith only [hm]
    linarith only [h4e, (abs_le.mp ht4).2, ht1_le, ht3_le, hz1e_lo]
  unfold charLog1RDeriv4; dsimp only
  change -16 * x + (R4 / (1 + R0) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R0) ^ 2 +
    12 * R2 * R1 ^ 2 / (1 + R0) ^ 3 - 6 * R1 ^ 4 / (1 + R0) ^ 4) ≤ 0
  have hd_lo : (105 / 100 : ℝ) ≤ 1 + R0 := by linarith only [hR0_lo]
  have hd_hi : 1 + R0 ≤ 114 / 100 := by linarith only [hR0_hi]
  have hd_pos : 0 < 1 + R0 := by linarith only [hd_lo]
  have h1 : R4 / (1 + R0) ≤ -17 / (114 / 100 : ℝ) := by
    rw [div_le_div_iff₀ hd_pos (by norm_num)]; nlinarith only [hR4_le, hd_hi, hd_pos]
  have h2 : 0 ≤ 4 * R3 * R1 := by nlinarith only [hR3_le, hR1_hi]
  have h3 : (3 * (247 / 100 : ℝ) ^ 2) / (114 / 100 : ℝ) ^ 2 ≤ (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R0) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hd_pos)]
    have hsq2 : (247 / 100 : ℝ) ^ 2 ≤ R2 ^ 2 := by nlinarith only [hR2_lo]
    have hden : (1 + R0) ^ 2 ≤ (114 / 100 : ℝ) ^ 2 := by nlinarith only [hd_lo, hd_hi]
    nlinarith only [h2, hsq2, hden]
  have h4 : 12 * R2 * R1 ^ 2 / (1 + R0) ^ 3 ≤ 12 * (351 / 100 : ℝ) * (82 / 100 : ℝ) ^ 2 / (105 / 100 : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos hd_pos 3) (by norm_num)]
    have hR1sq : R1 ^ 2 ≤ (82 / 100 : ℝ) ^ 2 := by nlinarith only [hR1_lo, hR1_hi]
    have hnum : 12 * R2 * R1 ^ 2 ≤ 12 * (351 / 100 : ℝ) * (82 / 100 : ℝ) ^ 2 := by
      nlinarith only [hR2_lo, hR2_hi, hR1sq, sq_nonneg R1]
    have hden : (105 / 100 : ℝ) ^ 3 ≤ (1 + R0) ^ 3 := pow_le_pow_left₀ (by norm_num) hd_lo 3
    nlinarith only [hnum, hden]
  have h5 : 0 ≤ 6 * R1 ^ 4 / (1 + R0) ^ 4 := by positivity
  linarith only [hx_ge, h1, h3, h4, h5]

/-- Exact closed-form expression for `L'''(u)` used on `charXVar 8 u ≥ 1/2`. -/
private noncomputable def chi8OddL3 (u : ℝ) : ℝ :=
  let χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
  let R0 := charRSeries 8 χZ .odd1 0 u
  let R1 := charRSeries 8 χZ .odd1 1 u
  let R2 := charRSeries 8 χZ .odd1 2 u
  let R3 := charRSeries 8 χZ .odd1 3 u;
  -8 * charXVar 8 u + R3 / (1 + R0) - 3 * R2 * R1 / (1 + R0) ^ 2 + 2 * R1 ^ 3 / (1 + R0) ^ 3

/-- **Regime 2 (`1/2 ≤ charXVar 8 u`):** `L'''(u) ≤ 0` directly (`1/2 ≤ x ≤ 1` and `1 ≤ x`). -/
private theorem chi8Odd_L3_nonpos_of_half_le_x {u : ℝ} (hu : 0 ≤ u) (hx_ge : (1 / 2 : ℝ) ≤ charXVar 8 u) :
    chi8OddL3 u ≤ 0 := by
  unfold chi8OddL3; dsimp only
  set χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
  set x := charXVar 8 u
  set z1 := 8 * x
  set z3 := 24 * x
  set R0 := charRSeries 8 χZ .odd1 0 u
  set R1 := charRSeries 8 χZ .odd1 1 u
  set R2 := charRSeries 8 χZ .odd1 2 u
  set R3 := charRSeries 8 χZ .odd1 3 u
  have hz1_ge4 : 4 ≤ z1 := by dsimp only [z1]; linarith only [hx_ge]
  have hz3_ge12 : 12 ≤ z3 := by dsimp only [z3]; linarith only [hx_ge]
  have he4 := exp_neg4_bounds
  obtain ⟨ht0, ht1, ht2, ht3, _⟩ := chi8Odd_tail5_all hu
  obtain ⟨hf01, hf11, hf21, hf31, _, hf03, hf13, hf23, hf33, _⟩ := chi8Odd_t3_t5_formulas u
  have hs := chi8Odd_RSeries_split5 (u := u) (by linarith only [hu])
  have he8_lo : (183 / 10000 : ℝ) ^ 2 ≤ Real.exp (-8) := by
    have hsq : Real.exp (-8) = (Real.exp (-4)) ^ 2 := by
      rw [show (-8 : ℝ) = (2 : ℕ) * (-4 : ℝ) by norm_num, Real.exp_natCast_mul]
    rw [hsq]; exact pow_le_pow_left₀ (by norm_num) he4.1 2
  have he12_hi : Real.exp (-12) ≤ (184 / 10000 : ℝ) ^ 3 := by
    have hcu : Real.exp (-12) = (Real.exp (-4)) ^ 3 := by
      rw [show (-12 : ℝ) = (3 : ℕ) * (-4 : ℝ) by norm_num, Real.exp_natCast_mul]
    rw [hcu]; exact pow_le_pow_left₀ (Real.exp_pos _).le he4.2.1 3
  by_cases hx1 : x ≤ 1
  · -- Sub-regime 2a: `1/2 ≤ x ≤ 1`, i.e. `4 ≤ z1 ≤ 8`
    have hz1_le8 : z1 ≤ 8 := by dsimp only [z1]; linarith only [hx1]
    have hez1_lo : (183 / 10000 : ℝ) ^ 2 ≤ Real.exp (-z1) :=
      he8_lo.trans (Real.exp_le_exp.mpr (by linarith only [hz1_le8]))
    have hez3_hi : Real.exp (-z3) ≤ (184 / 10000 : ℝ) ^ 3 :=
      (Real.exp_le_exp.mpr (by linarith only [hz3_ge12])).trans he12_hi
    have hR0_nn : 0 ≤ R0 := by
      have h0 : R0 = 3 * Real.exp (-z1) + (-5 * Real.exp (-z3)) + ∑' m : ℕ, charRTerm 8 χZ .odd1 0 (m + 5) u := by
        dsimp only [R0]; rw [hs 0, hf01, hf03]
      linarith only [h0, (abs_le.mp ht0).1, hez1_lo, hez3_hi]
    have hz1e_hi : z1 * Real.exp (-z1) ≤ 4 * (184 / 10000 : ℝ) :=
      (id_mul_exp_neg_antitone (by norm_num) hz1_ge4).trans (by nlinarith only [he4.2.1])
    have hz1e_lo : 8 * (183 / 10000 : ℝ) ^ 2 ≤ z1 * Real.exp (-z1) :=
      (by nlinarith only [he8_lo] : 8 * (183 / 10000 : ℝ) ^ 2 ≤ 8 * Real.exp (-8)).trans
        (id_mul_exp_neg_antitone (by linarith only [hz1_ge4]) hz1_le8)
    have hz3e_hi : z3 * Real.exp (-z3) ≤ 12 * (184 / 10000 : ℝ) ^ 3 :=
      (id_mul_exp_neg_antitone (by norm_num) hz3_ge12).trans (by nlinarith only [he12_hi])
    have hR1_lo : -(442 / 1000 : ℝ) ≤ R1 := by
      have h1 : R1 = -6 * z1 * Real.exp (-z1) + 10 * z3 * Real.exp (-z3) + ∑' m : ℕ, charRTerm 8 χZ .odd1 1 (m + 5) u := by
        dsimp only [R1]; rw [hs 1, hf11, hf13]
      have hpos3 : 0 ≤ 10 * z3 * Real.exp (-z3) := by positivity
      linarith only [h1, (abs_le.mp ht1).1, hz1e_hi, hpos3]
    have hR1_hi : R1 ≤ 0 := by
      have h1 : R1 = -6 * z1 * Real.exp (-z1) + 10 * z3 * Real.exp (-z3) + ∑' m : ℕ, charRTerm 8 χZ .odd1 1 (m + 5) u := by
        dsimp only [R1]; rw [hs 1, hf11, hf13]
      linarith only [h1, (abs_le.mp ht1).2, hz1e_lo, hz3e_hi]
    have hR2_hi : R2 ≤ 266 / 100 := by
      have h2 : R2 = 12 * (z1 ^ 2 - z1) * Real.exp (-z1) + -20 * (z3 ^ 2 - z3) * Real.exp (-z3) +
          ∑' m : ℕ, charRTerm 8 χZ .odd1 2 (m + 5) u := by dsimp only [R2]; rw [hs 2, hf21, hf23]
      have ha : (z1 ^ 2 - z1) * Real.exp (-z1) ≤ (4 ^ 2 - 4 : ℝ) * Real.exp (-4) :=
        sq_sub_id_mul_exp_neg_antitone (by norm_num) hz1_ge4
      have h3 : 0 ≤ (z3 ^ 2 - z3) * Real.exp (-z3) :=
        mul_nonneg (by nlinarith only [hz3_ge12]) (Real.exp_pos _).le
      linarith only [h2, (abs_le.mp ht2).2, ha, h3, he4.2.1]
    have hR2_nn : 0 ≤ R2 := by
      have h2 : R2 = 12 * (z1 ^ 2 - z1) * Real.exp (-z1) + -20 * (z3 ^ 2 - z3) * Real.exp (-z3) +
          ∑' m : ℕ, charRTerm 8 χZ .odd1 2 (m + 5) u := by dsimp only [R2]; rw [hs 2, hf21, hf23]
      have ha : (8 ^ 2 - 8 : ℝ) * Real.exp (-8) ≤ (z1 ^ 2 - z1) * Real.exp (-z1) :=
        sq_sub_id_mul_exp_neg_antitone (by linarith only [hz1_ge4]) hz1_le8
      have h3 : (z3 ^ 2 - z3) * Real.exp (-z3) ≤ z3 ^ 2 * Real.exp (-z3) := by
        nlinarith only [hz3_ge12, Real.exp_pos (-z3)]
      have h3b : z3 ^ 2 * Real.exp (-z3) ≤ 12 ^ 2 * (184 / 10000 : ℝ) ^ 3 :=
        (pow_mul_exp_neg_antitone 2 (by norm_num) hz3_ge12).trans (by nlinarith only [he12_hi])
      linarith only [h2, (abs_le.mp ht2).1, ha, he8_lo, h3, h3b]
    have hR3_le : R3 ≤ 0 := by
      have h3e : R3 = -24 * z1 * (z1 ^ 2 - 3 * z1 + 1) * Real.exp (-z1) +
          40 * z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) +
          ∑' m : ℕ, charRTerm 8 χZ .odd1 3 (m + 5) u := by dsimp only [R3]; rw [hs 3, hf31, hf33]
      have hq1 : (1 / 7 : ℝ) * z1 ^ 2 ≤ z1 ^ 2 - 3 * z1 + 1 := by nlinarith only [hz1_ge4]
      have hpos1 : 0 ≤ z1 * Real.exp (-z1) := by positivity
      have ht1_le : -24 * z1 * (z1 ^ 2 - 3 * z1 + 1) * Real.exp (-z1) ≤ -(24 / 7 : ℝ) * (z1 ^ 3 * Real.exp (-z1)) := by
        have hm := mul_le_mul_of_nonneg_right hq1 hpos1; linarith only [hm]
      have hq3 : z3 ^ 2 - 3 * z3 + 1 ≤ z3 ^ 2 := by nlinarith only [hz3_ge12]
      have he3_eq : Real.exp (-z3) = Real.exp (-(2 * z1)) * Real.exp (-z1) := by
        rw [← Real.exp_add]; congr 1; dsimp only [z1, z3]; ring
      have he2z1 : Real.exp (-(2 * z1)) ≤ 34 / 100000 :=
        (Real.exp_le_exp.mpr (by linarith only [hz1_ge4])).trans he4.2.2
      have hpos3 : 0 ≤ z1 ^ 3 * Real.exp (-z1) := by positivity
      have ht3_le : 40 * z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) ≤ (4 / 10 : ℝ) * (z1 ^ 3 * Real.exp (-z1)) := by
        have h1 : 40 * z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) ≤ 40 * z3 ^ 3 * Real.exp (-z3) := by
          have hp : 0 ≤ 40 * z3 * Real.exp (-z3) := by positivity
          have hm := mul_le_mul_of_nonneg_left hq3 hp; linarith only [hm]
        have hz3_eq : z3 = 3 * z1 := by dsimp only [z1, z3]; ring
        have h2 : 40 * z3 ^ 3 * Real.exp (-z3) = 1080 * (Real.exp (-(2 * z1)) * (z1 ^ 3 * Real.exp (-z1))) := by
          rw [he3_eq, hz3_eq]; ring
        have hm := mul_le_mul_of_nonneg_right he2z1 hpos3
        linarith only [h1, h2, hm, hpos3]
      have hz1cube_lo : (512 : ℝ) * (183 / 10000 : ℝ) ^ 2 ≤ z1 ^ 3 * Real.exp (-z1) := by
        have h1 := pow_mul_exp_neg_antitone 3 (by norm_num; linarith only [hz1_ge4]) hz1_le8
        nlinarith only [h1, he8_lo]
      linarith only [h3e, (abs_le.mp ht3).2, ht1_le, ht3_le, hz1cube_lo]
    have hd_ge1 : 1 ≤ 1 + R0 := by linarith only [hR0_nn]
    have hd_pos : 0 < 1 + R0 := by linarith only [hd_ge1]
    have hterm1 : R3 / (1 + R0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hR3_le hd_pos.le
    have hterm2 : -(3 * R2 * R1) / (1 + R0) ^ 2 ≤ 3 * (266 / 100 : ℝ) * (442 / 1000 : ℝ) := by
      have hnum : -(3 * R2 * R1) ≤ 3 * (266 / 100 : ℝ) * (442 / 1000 : ℝ) := by
        nlinarith only [hR2_nn, hR2_hi, hR1_lo, hR1_hi]
      have hden : 1 ≤ (1 + R0) ^ 2 := by nlinarith only [hd_ge1]
      rw [div_le_iff₀ (sq_pos_of_pos hd_pos)]; nlinarith only [hnum, hden]
    have hterm3 : 2 * R1 ^ 3 / (1 + R0) ^ 3 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hR1_hi, sq_nonneg R1]) (pow_pos hd_pos 3).le
    have hneg_eq : -(3 * R2 * R1 / (1 + R0) ^ 2) = -(3 * R2 * R1) / (1 + R0) ^ 2 := by ring
    linarith only [hx_ge, hterm1, hterm2, hterm3, hneg_eq]
  · -- Sub-regime 2b: `1 ≤ x`, i.e. `8 ≤ z1`, `24 ≤ z3`
    have hx_ge1 : 1 ≤ x := le_of_not_ge hx1
    have hz1_ge8 : 8 ≤ z1 := by dsimp only [z1]; linarith only [hx_ge1]
    have hz3_ge24 : 24 ≤ z3 := by dsimp only [z3]; linarith only [hx_ge1]
    have he24_hi : Real.exp (-24) ≤ (34 / 100000 : ℝ) ^ 3 := by
      have hcu : Real.exp (-24) = (Real.exp (-8)) ^ 3 := by
        rw [show (-24 : ℝ) = (3 : ℕ) * (-8 : ℝ) by norm_num, Real.exp_natCast_mul]
      rw [hcu]; exact pow_le_pow_left₀ (Real.exp_pos _).le he4.2.2 3
    have hez1_hi : Real.exp (-z1) ≤ 34 / 100000 := (Real.exp_le_exp.mpr (by linarith only [hz1_ge8])).trans he4.2.2
    have hez3_hi : Real.exp (-z3) ≤ (34 / 100000 : ℝ) ^ 3 :=
      (Real.exp_le_exp.mpr (by linarith only [hz3_ge24])).trans he24_hi
    have hpow_z1 : ∀ d : ℕ, d ≤ 3 → z1 ^ d * Real.exp (-z1) ≤ 8 ^ d * (34 / 100000 : ℝ) := fun d hd =>
      (pow_mul_exp_neg_antitone d (by exact_mod_cast (by linarith : d ≤ 8)) hz1_ge8).trans
        (mul_le_mul_of_nonneg_left he4.2.2 (by positivity))
    have hpow_z3 : ∀ d : ℕ, d ≤ 3 → z3 ^ d * Real.exp (-z3) ≤ 24 ^ d * (34 / 100000 : ℝ) ^ 3 := fun d hd =>
      (pow_mul_exp_neg_antitone d (by exact_mod_cast (by linarith : d ≤ 24)) hz3_ge24).trans
        (mul_le_mul_of_nonneg_left he24_hi (by positivity))
    have hR0_abs : |R0| ≤ 1 / 100 := by
      have h0 : R0 = 3 * Real.exp (-z1) + (-5 * Real.exp (-z3)) + ∑' m : ℕ, charRTerm 8 χZ .odd1 0 (m + 5) u := by
        dsimp only [R0]; rw [hs 0, hf01, hf03]
      rw [abs_le]; constructor <;>
        linarith only [h0, (abs_le.mp ht0).1, (abs_le.mp ht0).2, hez1_hi, hez3_hi, Real.exp_pos (-z1), Real.exp_pos (-z3)]
    have hR1_abs : |R1| ≤ 1 / 10 := by
      have h1e : R1 = -6 * z1 * Real.exp (-z1) + 10 * z3 * Real.exp (-z3) + ∑' m : ℕ, charRTerm 8 χZ .odd1 1 (m + 5) u := by
        dsimp only [R1]; rw [hs 1, hf11, hf13]
      have h1 := hpow_z1 1 (by norm_num); have h3 := hpow_z3 1 (by norm_num)
      simp only [pow_one] at h1 h3
      have hp1 : 0 ≤ z1 * Real.exp (-z1) := by positivity
      have hp3 : 0 ≤ z3 * Real.exp (-z3) := by positivity
      rw [abs_le]; constructor <;> linarith only [h1e, (abs_le.mp ht1).1, (abs_le.mp ht1).2, h1, h3, hp1, hp3]
    have hR2_abs : |R2| ≤ 3 / 10 := by
      have h2e : R2 = 12 * (z1 ^ 2 - z1) * Real.exp (-z1) + -20 * (z3 ^ 2 - z3) * Real.exp (-z3) +
          ∑' m : ℕ, charRTerm 8 χZ .odd1 2 (m + 5) u := by dsimp only [R2]; rw [hs 2, hf21, hf23]
      have h1 := hpow_z1 2 (by norm_num); have h3 := hpow_z3 2 (by norm_num)
      have ha1a : 0 ≤ (z1 ^ 2 - z1) * Real.exp (-z1) :=
        mul_nonneg (by nlinarith only [hz1_ge8]) (Real.exp_pos _).le
      have ha1b : (z1 ^ 2 - z1) * Real.exp (-z1) ≤ z1 ^ 2 * Real.exp (-z1) := by nlinarith only [hz1_ge8, Real.exp_pos (-z1)]
      have ha3a : 0 ≤ (z3 ^ 2 - z3) * Real.exp (-z3) :=
        mul_nonneg (by nlinarith only [hz3_ge24]) (Real.exp_pos _).le
      have ha3b : (z3 ^ 2 - z3) * Real.exp (-z3) ≤ z3 ^ 2 * Real.exp (-z3) := by nlinarith only [hz3_ge24, Real.exp_pos (-z3)]
      rw [abs_le]; constructor <;>
        linarith only [h2e, (abs_le.mp ht2).1, (abs_le.mp ht2).2, h1, h3, ha1a, ha1b, ha3a, ha3b]
    have hR3_abs : |R3| ≤ 43 / 10 := by
      have h3e : R3 = -24 * z1 * (z1 ^ 2 - 3 * z1 + 1) * Real.exp (-z1) +
          40 * z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) +
          ∑' m : ℕ, charRTerm 8 χZ .odd1 3 (m + 5) u := by dsimp only [R3]; rw [hs 3, hf31, hf33]
      have h1 := hpow_z1 3 (by norm_num); have h3 := hpow_z3 3 (by norm_num)
      have hq1a : 0 ≤ z1 ^ 2 - 3 * z1 + 1 := by nlinarith only [hz1_ge8]
      have hq1b : z1 ^ 2 - 3 * z1 + 1 ≤ z1 ^ 2 := by nlinarith only [hz1_ge8]
      have hp1 : 0 ≤ z1 * Real.exp (-z1) := by positivity
      have ha1a : 0 ≤ z1 * (z1 ^ 2 - 3 * z1 + 1) * Real.exp (-z1) := by
        have := mul_nonneg hq1a hp1; linarith only [this]
      have ha1b : z1 * (z1 ^ 2 - 3 * z1 + 1) * Real.exp (-z1) ≤ z1 ^ 3 * Real.exp (-z1) := by
        have := mul_le_mul_of_nonneg_right hq1b hp1; linarith only [this]
      have hq3a : 0 ≤ z3 ^ 2 - 3 * z3 + 1 := by nlinarith only [hz3_ge24]
      have hq3b : z3 ^ 2 - 3 * z3 + 1 ≤ z3 ^ 2 := by nlinarith only [hz3_ge24]
      have hp3 : 0 ≤ z3 * Real.exp (-z3) := by positivity
      have ha3a : 0 ≤ z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) := by
        have := mul_nonneg hq3a hp3; linarith only [this]
      have ha3b : z3 * (z3 ^ 2 - 3 * z3 + 1) * Real.exp (-z3) ≤ z3 ^ 3 * Real.exp (-z3) := by
        have := mul_le_mul_of_nonneg_right hq3b hp3; linarith only [this]
      rw [abs_le]; constructor <;>
        linarith only [h3e, (abs_le.mp ht3).1, (abs_le.mp ht3).2, h1, h3, ha1a, ha1b, ha3a, ha3b]
    have hd_lo : (99 / 100 : ℝ) ≤ 1 + R0 := by linarith only [(abs_le.mp hR0_abs).1]
    have hd_pos : 0 < 1 + R0 := by linarith only [hd_lo]
    have h1 : R3 / (1 + R0) ≤ (43 / 10 : ℝ) / (99 / 100 : ℝ) := by
      rw [div_le_div_iff₀ hd_pos (by norm_num)]; nlinarith only [(abs_le.mp hR3_abs).2, hd_lo, hd_pos]
    have h2 : -(3 * R2 * R1) / (1 + R0) ^ 2 ≤ (3 * (3 / 10 : ℝ) * (1 / 10 : ℝ)) / (99 / 100 : ℝ) ^ 2 := by
      have hnum : -(3 * R2 * R1) ≤ 3 * (3 / 10 : ℝ) * (1 / 10 : ℝ) := by
        have ha2 := abs_le.mp hR2_abs; have ha1 := abs_le.mp hR1_abs; nlinarith only [ha2.1, ha2.2, ha1.1, ha1.2]
      rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by norm_num)]
      have hden : (99 / 100 : ℝ) ^ 2 ≤ (1 + R0) ^ 2 := by nlinarith only [hd_lo]
      nlinarith only [hnum, hden]
    have h3 : 2 * R1 ^ 3 / (1 + R0) ^ 3 ≤ (2 * (1 / 10 : ℝ) ^ 3) / (99 / 100 : ℝ) ^ 3 := by
      have hnum : 2 * R1 ^ 3 ≤ 2 * (1 / 10 : ℝ) ^ 3 := by
        have ha1 := abs_le.mp hR1_abs
        have hsq : R1 ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith only [ha1.1, ha1.2]
        nlinarith only [ha1.1, ha1.2, hsq, sq_nonneg R1]
      rw [div_le_div_iff₀ (pow_pos hd_pos 3) (by norm_num)]
      have hden : (99 / 100 : ℝ) ^ 3 ≤ (1 + R0) ^ 3 := pow_le_pow_left₀ (by norm_num) hd_lo 3
      nlinarith only [hnum, hden]
    have hneg_eq : -(3 * R2 * R1 / (1 + R0) ^ 2) = -(3 * R2 * R1) / (1 + R0) ^ 2 := by ring
    linarith only [hx_ge1, h1, h2, h3, hneg_eq]

-- ============================================================================
-- SECTION 3 (`GRH21-A` CAPSTONE): UNCONDITIONAL ALL-`n` DEGREE-2 TURÁN FOR `d = -8`
-- ============================================================================

/-- **`GRH21-A` CAPSTONE (Unconditional ALL-`n` Degree-2 Turán & Jensen Hyperbolicity for `L(s, χ_{-8})`):**
    Breaks `RH-GUARD-13` completely (`L''(0) > 0`, non-log-concave at `u = 0`) and proves
    unconditionally for **EVERY `n : ℕ`** (`0`-prefix pure analytic!):
    `0 < γ_n(χ_{-8}) ∧ γ_n(χ_{-8}) * γ_{n+2}(χ_{-8}) ≤ γ_{n+1}(χ_{-8})^2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n)`. -/
theorem dirichlet_chiNeg8_all_n_turan_and_deg2_jensen_hyperbolic (n : ℕ) :
    let χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
    let γ := charPolyaJensenGamma 8 χZ .odd1
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  dsimp only
  have h8c := certified_tierA_seven_fundamental_discriminants.2.2.2.1
  have h8p := char4_char8_primitive_and_lifts.2.2
  set χZ : ℤ → ℤ := fun m => ZMod.χ₈' (m : ZMod 8)
  have hlift : IsRealCharLift 8 char8OddC χZ := h8c.2.2.2.1
  have ha3 : charAShift 3 = 24 := by unfold charAShift; norm_num
  have ha4 : charAShift 4 = 35 := by unfold charAShift; norm_num
  have h1R_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + charRSeries 8 χZ .odd1 0 t := fun t ht => by
    have hx : (31 / 100 : ℝ) ≤ charXVar 8 t := by
      unfold charXVar
      have he : (4 / 5 : ℝ) ≤ Real.exp (2 * t) :=
        (by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))] : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ))).trans
          (Real.exp_le_exp.mpr (by linarith))
      nlinarith only [Real.pi_gt_d4, he]
    have ht0 := char_tail_abs_le (by norm_num) hlift .odd1 0 4 0 (B := 1) (xmin := 31 / 100) (ez0 := 1 / 40000) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun z hz => by simpa using polyaEPoly_abs_le_Bd 0 hz) (by rw [ha4]; norm_num)
      (exp_neg_le_of_pt5' (m := 8) (xN := 135000) (eHi := 25925) (by norm_num) rfl (by rw [ha4]; norm_num) (by norm_num))
      (exp_neg_le_of_pt5' (m := 1) (xN := 100000) (eHi := 36789) (by norm_num) rfl (by norm_num) (by norm_num)) ht hx
    rw [charRSeries_split_prefix (by norm_num) hlift .odd1 0 4 ht,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : charRTerm 8 χZ .odd1 0 0 t = 0 := by unfold charRTerm; dsimp only [χZ]; rw [show ZMod.χ₈' (((0 + 2 : ℕ) : ℤ) : ZMod 8) = 0 from rfl]; simp
    have h2 : charRTerm 8 χZ .odd1 0 2 t = 0 := by unfold charRTerm; dsimp only [χZ]; rw [show ZMod.χ₈' (((2 + 2 : ℕ) : ℤ) : ZMod 8) = 0 from rfl]; simp
    have h1_nn : 0 ≤ charRTerm 8 χZ .odd1 0 1 t := by
      unfold charRTerm charWeight; dsimp only [χZ]; simp only [polyaEPoly]; rw [show ZMod.χ₈' (((1 + 2 : ℕ) : ℤ) : ZMod 8) = 1 from rfl]; push_cast; positivity
    have h3_le : |charRTerm 8 χZ .odd1 0 3 t| ≤ 1 / 100 := by
      unfold charRTerm charWeight; dsimp only [χZ]; simp only [polyaEPoly]; rw [show ZMod.χ₈' (((3 + 2 : ℕ) : ℤ) : ZMod 8) = -1 from rfl]
      have harg : ((-1 : ℤ) : ℝ) * ((3 + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ 0 * 1 * Real.exp (-(charAShift 3 * charXVar 8 t)) =
          -(5 * Real.exp (-(charAShift 3 * charXVar 8 t))) := by push_cast; ring
      rw [harg, abs_neg, abs_of_pos (by positivity)]
      have he : Real.exp (-(charAShift 3 * charXVar 8 t)) ≤ 1 / 1000 :=
        exp_neg_le_of_pt5' (m := 6) (xN := 124000) (eHi := 28940) (by norm_num) rfl (by rw [ha3]; linarith only [hx]) (by norm_num)
      linarith only [he]
    dsimp only at ht0; rw [ha4] at ht0
    have htb := (abs_le.mp ht0).1; have h3b := (abs_le.mp h3_le).1
    rw [h0, h2]; norm_num at htb; linarith only [h1_nn, htb, h3b]
  have hfull := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h8c.1 h8c.2.1 h8c.2.2.1 hlift
    (Or.inr ⟨rfl, h8p.2.2.1⟩) rfl h1R_pos
  have hchain := hfull.1
  have hodd0 := hfull.2
  let Φ := charPolyaKernel 8 χZ .odd1
  let Φ' := charPhiDeriv 8 χZ .odd1
  let L : ℝ → ℝ := fun u => Real.log (Φ u)
  -- Identify `iteratedDeriv 3 L u = chi8OddL3 u` for all `u > -1/10`
  have hL3_eq : ∀ u : ℝ, -(1 / 10 : ℝ) < u → iteratedDeriv 3 L u = chi8OddL3 u := fun u hu => by
    let D2 : ℝ → ℝ := fun s =>
      -4 * charXVar 8 s +
        (charRSeries 8 χZ .odd1 2 s * (1 + charRSeries 8 χZ .odd1 0 s) - charRSeries 8 χZ .odd1 1 s ^ 2) /
          (1 + charRSeries 8 χZ .odd1 0 s) ^ 2
    have heq2 : iteratedDeriv 2 L =ᶠ[𝓝 u] D2 := by
      filter_upwards [Ioi_mem_nhds hu] with s hs
      exact (hchain s hs).2.2.2.2.1
    have ⟨hR1, hR2, hR3, _⟩ := charRSeries_hasDerivAt (by norm_num) hlift .odd1 hu
    have h1R := h1R_pos u hu
    have hdx : HasDerivAt (charXVar 8) (2 * charXVar 8 u) u := by
      unfold charXVar; simp only [Nat.cast_ofNat]
      exact ((((hasDerivAt_id u).const_mul 2).exp).const_mul (Real.pi / 8)).congr_deriv (by simp only [id_eq]; ring)
    have h1 : HasDerivAt (fun s => -4 * charXVar 8 s) (-8 * charXVar 8 u) u :=
      (hdx.const_mul (-4)).congr_deriv (by ring)
    have hnum := (hR3.mul (hR1.const_add 1)).sub (hR2.pow 2)
    have hden := (hR1.const_add 1).pow 2
    have h2 : HasDerivAt (fun s =>
        (charRSeries 8 χZ .odd1 2 s * (1 + charRSeries 8 χZ .odd1 0 s) - charRSeries 8 χZ .odd1 1 s ^ 2) /
          (1 + charRSeries 8 χZ .odd1 0 s) ^ 2)
        (charRSeries 8 χZ .odd1 3 u / (1 + charRSeries 8 χZ .odd1 0 u) -
          3 * charRSeries 8 χZ .odd1 2 u * charRSeries 8 χZ .odd1 1 u / (1 + charRSeries 8 χZ .odd1 0 u) ^ 2 +
          2 * charRSeries 8 χZ .odd1 1 u ^ 3 / (1 + charRSeries 8 χZ .odd1 0 u) ^ 3) u := by
      refine (hnum.div hden (pow_ne_zero 2 h1R.ne')).congr_deriv ?_
      simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
      field_simp [h1R.ne']; ring
    have hd3 : HasDerivAt D2 (chi8OddL3 u) u := (h1.add h2).congr_deriv (by unfold chi8OddL3; ring)
    rw [iteratedDeriv_succ, heq2.deriv_eq]; exact hd3.deriv
  -- Prove `iteratedDeriv 3 L u ≤ 0` globally for EVERY `u ≥ 0`!
  set u_split : ℝ := Real.log (4 / Real.pi) / 2
  have hu_split_pos : 0 < u_split := by
    dsimp only [u_split]
    have h1 : 1 < 4 / Real.pi := by rw [one_lt_div Real.pi_pos]; exact Real.pi_lt_four
    exact div_pos (Real.log_pos h1) two_pos
  have hx_split : charXVar 8 u_split = 1 / 2 := by
    unfold charXVar; dsimp only [u_split]
    rw [show 2 * (Real.log (4 / Real.pi) / 2) = Real.log (4 / Real.pi) by ring,
      Real.exp_log (div_pos (by norm_num) Real.pi_pos)]
    field_simp [Real.pi_pos.ne']; norm_num
  have hL3_nonpos : ∀ u : ℝ, 0 ≤ u → iteratedDeriv 3 L u ≤ 0 := fun u hu => by
    by_cases hle : u ≤ u_split
    · have hL3_anti : AntitoneOn (iteratedDeriv 3 L) (Set.Icc 0 u_split) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 u_split)
          (continuousOn_of_forall_continuousAt fun t ht => (hchain t (by linarith [ht.1])).2.2.2.2.2.2.continuousAt)
          (fun t ht => (hchain t (by linarith [(interior_subset ht).1])).2.2.2.2.2.2.differentiableAt.differentiableWithinAt)
          fun t ht => by
            have htI : t ∈ Set.Icc 0 u_split := interior_subset ht
            rw [(hchain t (by linarith [htI.1])).2.2.2.2.2.2.deriv]
            have hx_t : charXVar 8 t ≤ 1 / 2 := by
              rw [← hx_split]; unfold charXVar
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [htI.2])) (by positivity)
            exact chi8Odd_L4_nonpos_of_x_le_half htI.1 hx_t
      exact (hL3_anti ⟨le_rfl, hu_split_pos.le⟩ ⟨hu, hle⟩ hu).trans_eq hodd0.2
    · have hu_gt : u_split < u := lt_of_not_ge hle
      have hx_u : (1 / 2 : ℝ) ≤ charXVar 8 u := by
        rw [← hx_split]; unfold charXVar
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      rw [hL3_eq u (by linarith)]
      exact chi8Odd_L3_nonpos_of_half_le_x hu hx_u
  -- From `L''' ≤ 0` globally: `L''` antitone on `[0, ∞)` → `u L''(u) ≤ L'(u)` → `-Φ'/(u Φ)` monotone!
  have hL2_anti : AntitoneOn (iteratedDeriv 2 L) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hchain u (by linarith [Set.mem_Ici.mp hu])).2.2.2.2.2.1.continuousAt)
      (fun u hu => (hchain u (by linarith [show (0 : ℝ) < u by simpa [interior_Ici] using hu])).2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hchain u (by linarith)).2.2.2.2.2.1.deriv]; exact hL3_nonpos u hu0
  have huL2_le_L1 : ∀ u ∈ Set.Ioi (0 : ℝ), u * iteratedDeriv 2 L u ≤ deriv L u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (deriv L) (iteratedDeriv 2 L) hu_pos
      (continuousOn_of_forall_continuousAt fun t ht => (hchain t (by linarith [ht.1])).2.2.2.1.continuousAt)
      (fun t ht => (hchain t (by linarith [ht.1])).2.2.2.1)
    rw [hodd0.1, sub_zero, sub_zero] at hξ_eq
    have hanti : iteratedDeriv 2 L u ≤ deriv L u / u := hξ_eq ▸ hL2_anti hξ_mem.1.le hu_pos.le hξ_mem.2.le
    have hmul := mul_le_mul_of_nonneg_left hanti hu_pos.le
    rwa [mul_div_cancel₀ _ hu_pos.ne'] at hmul
  have hF_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -deriv L t / t) ((deriv L u - u * iteratedDeriv 2 L u) / u ^ 2) u := fun u hu => by
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    refine ((hchain u (by linarith [Set.mem_Ioi.mp hu])).2.2.2.1.neg.div (hasDerivAt_id u) hu_ne).congr_deriv ?_
    simp only [id_eq, Pi.neg_apply]; field_simp [hu_ne]; ring
  have hmono_L : MonotoneOn (fun t : ℝ => -deriv L t / t) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hF_deriv u hu).continuousAt)
      (fun u hu => (hF_deriv u (by simpa [interior_Ioi] using hu)).differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu_mem : u ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hu
        rw [(hF_deriv u hu_mem).deriv]; exact div_nonneg (by linarith [huL2_le_L1 u hu_mem]) (sq_nonneg u)
  have hL_d1 : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt L (Φ' u / Φ u) u := fun u hu =>
    (hchain u (by linarith [Set.mem_Ici.mp hu])).2.1.log (hchain u (by linarith [Set.mem_Ici.mp hu])).1.ne'
  have hmono : MonotoneOn (fun u : ℝ => -Φ' u / (u * Φ u)) (Set.Ioi 0) := fun a ha b hb hab => by
    have hfa : -Φ' a / (a * Φ a) = -deriv L a / a := by rw [(hL_d1 a (Set.mem_Ioi.mp ha).le).deriv]; ring
    have hfb : -Φ' b / (b * Φ b) = -deriv L b / b := by rw [(hL_d1 b (Set.mem_Ioi.mp hb).le).deriv]; ring
    dsimp only; rw [hfa, hfb]; exact hmono_L ha hb hab
  -- Uniform `|R_0|, |R_1| ≤ 2` on `u ≥ 0` for integrability & boundary decay
  have hR01_bd : ∀ u : ℝ, 0 ≤ u → |charRSeries 8 χZ .odd1 0 u| ≤ 2 ∧ |charRSeries 8 χZ .odd1 1 u| ≤ 2 := fun u hu => by
    have hx : (392 / 1000 : ℝ) ≤ charXVar 8 u := by
      unfold charXVar; nlinarith only [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]
    have hz1 : (3136 / 1000 : ℝ) ≤ 8 * charXVar 8 u := by linarith only [hx]
    have hz3 : (9408 / 1000 : ℝ) ≤ 24 * charXVar 8 u := by linarith only [hx]
    have hez1 : Real.exp (-(8 * charXVar 8 u)) ≤ 435 / 10000 :=
      exp_neg_le_of_pt5' (m := 2) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by linarith only [hz1]) (by norm_num)
    have hez3 : Real.exp (-(24 * charXVar 8 u)) ≤ 1 / 12000 :=
      exp_neg_le_of_pt5' (m := 6) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by linarith only [hz3]) (by norm_num)
    have he_p1 : Real.exp (-(3136 / 1000 : ℝ)) ≤ 435 / 10000 :=
      exp_neg_le_of_pt5' (m := 2) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by norm_num) (by norm_num)
    have he_p3 : Real.exp (-(9408 / 1000 : ℝ)) ≤ 1 / 12000 :=
      exp_neg_le_of_pt5' (m := 6) (xN := 156800) (eHi := 20847) (by norm_num) rfl (by norm_num) (by norm_num)
    obtain ⟨ht0, ht1, _, _, _⟩ := chi8Odd_tail5_all hu
    obtain ⟨hf01, hf11, _, _, _, hf03, hf13, _, _, _⟩ := chi8Odd_t3_t5_formulas u
    have hs := chi8Odd_RSeries_split5 (u := u) (by linarith only [hu])
    have h1e : 8 * charXVar 8 u * Real.exp (-(8 * charXVar 8 u)) ≤ (3136 / 1000 : ℝ) * (435 / 10000 : ℝ) :=
      (id_mul_exp_neg_antitone (by norm_num) hz1).trans (by nlinarith only [he_p1])
    have h3e : 24 * charXVar 8 u * Real.exp (-(24 * charXVar 8 u)) ≤ (9408 / 1000 : ℝ) * (1 / 12000 : ℝ) :=
      (id_mul_exp_neg_antitone (by norm_num) hz3).trans (by nlinarith only [he_p3])
    constructor
    · rw [hs 0, hf01, hf03, abs_le]
      constructor <;> linarith only [(abs_le.mp ht0).1, (abs_le.mp ht0).2, hez1, hez3, Real.exp_pos (-(8 * charXVar 8 u)), Real.exp_pos (-(24 * charXVar 8 u))]
    · rw [hs 1, hf11, hf13, abs_le]
      have hp1 : 0 ≤ 8 * charXVar 8 u * Real.exp (-(8 * charXVar 8 u)) := by positivity
      have hp3 : 0 ≤ 24 * charXVar 8 u * Real.exp (-(24 * charXVar 8 u)) := by positivity
      constructor <;> linarith only [(abs_le.mp ht1).1, (abs_le.mp ht1).2, h1e, h3e, hp1, hp3]
  -- Integrability & boundary decay
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u := fun u hu => (hchain u (by linarith [Set.mem_Ioi.mp hu])).1
  have hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0 := (hchain 0 (by norm_num)).2.1.continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u := fun u hu => (hchain u (by linarith [Set.mem_Ioi.mp hu])).2.1
  have hT0_dom : ∀ A : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
      charT0 8 .odd1 u * Real.exp (A * u) ≤ M * Real.exp (-u) := fun A => by
    obtain ⟨M, hM, hMbd⟩ := double_exp_dom_exp (by positivity : (0 : ℝ) < Real.pi / (8 : ℝ)) (A + charAlpha .odd1)
    refine ⟨4 * M, by positivity, fun u hu => ?_⟩
    unfold charT0 charXVar; simp only [Nat.cast_ofNat]
    have harg : 4 * Real.exp (charAlpha .odd1 * u) * Real.exp (-(Real.pi / 8 * Real.exp (2 * u))) * Real.exp (A * u) =
        4 * Real.exp ((A + charAlpha .odd1) * u - (Real.pi / 8) * Real.exp (2 * u)) := by
      rw [mul_assoc 4, mul_assoc 4, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [harg, mul_assoc]; exact mul_le_mul_of_nonneg_left (hMbd u hu) (by norm_num)
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hpow_exp : ∀ (m : ℕ) {u : ℝ}, 0 ≤ u → u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u := fun m {u} hu =>
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)
  have hphi_le : ∀ u : ℝ, 0 ≤ u → Φ u ≤ 3 * charT0 8 .odd1 u := fun u hu => by
    dsimp only [Φ]; rw [charPolyaKernel_eq_T0_mul_one_add_R (by norm_num) hlift rfl .odd1 u]
    have hT0_nn : 0 ≤ charT0 8 .odd1 u := by unfold charT0; positivity
    nlinarith only [hT0_nn, (abs_le.mp (hR01_bd u hu).1).2]
  have hpow_phi_bd : ∀ (m : ℕ), ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → u ^ m * Φ u ≤ C * Real.exp (-u) := fun m => by
    obtain ⟨M, _, hMbd⟩ := hT0_dom 1
    refine ⟨3 * (Nat.factorial m : ℝ) * M, fun u hu => ?_⟩
    calc u ^ m * Φ u ≤ ((Nat.factorial m : ℝ) * Real.exp u) * (3 * charT0 8 .odd1 u) :=
          mul_le_mul (hpow_exp m hu) (hphi_le u hu) (hchain u (by linarith)).1.le (by positivity)
      _ = 3 * (Nat.factorial m : ℝ) * (charT0 8 .odd1 u * Real.exp (1 * u)) := by rw [one_mul]; ring
      _ ≤ 3 * (Nat.factorial m : ℝ) * (M * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hMbd u hu) (by positivity)
      _ = 3 * (Nat.factorial m : ℝ) * M * Real.exp (-u) := by ring
  have hint_mom : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k) * Φ u) (Set.Ioi 0) := fun k => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * k)
    refine (hint_e.const_mul C).mono'
      (((continuous_pow (2 * k)).continuousOn.mul
        (continuousOn_of_forall_continuousAt fun u hu => (hderiv u hu).continuousAt)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u hu).le)]
    exact hCbd u (Set.mem_Ioi.mp hu).le
  have hint_der : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0) := fun k => by
    obtain ⟨M, _, hMbd⟩ := hT0_dom 3
    have hcont_der : ContinuousOn Φ' (Set.Ioi 0) := by
      dsimp only [Φ']; unfold charPhiDeriv
      refine ContinuousOn.mul (by unfold charT0 charXVar; fun_prop)
        (ContinuousOn.add (ContinuousOn.mul (by unfold charXVar; fun_prop)
          (continuousOn_const.add (continuousOn_of_forall_continuousAt fun u hu =>
            (charRSeries_hasDerivAt (by norm_num) hlift .odd1 (by linarith [Set.mem_Ioi.mp hu])).1.continuousAt)))
          (continuousOn_of_forall_continuousAt fun u hu =>
            (charRSeries_hasDerivAt (by norm_num) hlift .odd1 (by linarith [Set.mem_Ioi.mp hu])).2.1.continuousAt))
    refine (hint_e.const_mul (20 * (Nat.factorial (2 * k + 1) : ℝ) * M)).mono'
      (((continuous_pow (2 * k + 1)).continuousOn.mul hcont_der).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hder_le : |Φ' u| ≤ 20 * charT0 8 .odd1 u * Real.exp (2 * u) := by
      dsimp only [Φ']; unfold charPhiDeriv
      have hT0_nn : 0 ≤ charT0 8 .odd1 u := by unfold charT0; positivity
      have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
      have hx_nn : 0 ≤ charXVar 8 u := by unfold charXVar; positivity
      have hx_le : charXVar 8 u ≤ Real.exp (2 * u) := by unfold charXVar; nlinarith only [Real.pi_lt_four, Real.exp_pos (2 * u)]
      have hR0 := abs_le.mp (hR01_bd u hu0).1
      have hR1 := (hR01_bd u hu0).2
      have h1 : |charAlpha .odd1 - 2 * charXVar 8 u| ≤ 4 * Real.exp (2 * u) := by
        unfold charAlpha; rw [abs_le]; constructor <;> linarith only [he2u, hx_nn, hx_le]
      have h2 : |1 + charRSeries 8 χZ .odd1 0 u| ≤ 3 := by rw [abs_le]; constructor <;> linarith only [hR0.1, hR0.2]
      have hbr : |(charAlpha .odd1 - 2 * charXVar 8 u) * (1 + charRSeries 8 χZ .odd1 0 u) + charRSeries 8 χZ .odd1 1 u| ≤
          20 * Real.exp (2 * u) :=
        (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith only [h1, h2, hR1, he2u, abs_nonneg (charAlpha .odd1 - 2 * charXVar 8 u)])
      rw [abs_mul, abs_of_nonneg hT0_nn]; nlinarith only [hT0_nn, hbr]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    calc u ^ (2 * k + 1) * |Φ' u|
        ≤ ((Nat.factorial (2 * k + 1) : ℝ) * Real.exp u) * (20 * charT0 8 .odd1 u * Real.exp (2 * u)) :=
          mul_le_mul (hpow_exp (2 * k + 1) hu0) hder_le (abs_nonneg _) (by positivity)
      _ = 20 * (Nat.factorial (2 * k + 1) : ℝ) * (charT0 8 .odd1 u * Real.exp (3 * u)) := by
          have he3 : Real.exp u * Real.exp (2 * u) = Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination 20 * (Nat.factorial (2 * k + 1) : ℝ) * charT0 8 .odd1 u * he3
      _ ≤ 20 * (Nat.factorial (2 * k + 1) : ℝ) * (M * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left (hMbd u hu0) (by positivity)
      _ = 20 * (Nat.factorial (2 * k + 1) : ℝ) * M * Real.exp (-u) := by ring
  have htend : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0) := fun k => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * k + 1)
    exact squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (hchain u (by linarith)).1.le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hCbd u hu)
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
  exact turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone hpos hcont0 hderiv hint_mom hint_der htend hmono n

end

#print axioms dirichlet_chiNeg8_all_n_turan_and_deg2_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi8OddAllNTuranJensenTheorem
