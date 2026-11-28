module

public import Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
public import RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge
public import RiemannHypothesis.Research.StechkinHigherCosineStripWideningEngine
public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ProjRatHemisphereBridge

open Complex Metric
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHigherCosineStripWideningEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge

@[expose] public section

/-!
# Stage 10 Adapter: `ProjRatCayley` ↔ `#085` Hemisphere Chart (`u(s) = 1 - 1/s`) & `GRH60b` (`1/2500`)

One-way quarantined complex adapter (`quarantined_rc: true`, importing pure-ℤ `ProjRatCayleyEscapeBridge`
only in `RiemannHypothesis.Research`):
1. Lifts `ProjRat` onto the complex unit circle `projRatToCircle : ProjRat → ℂ` (`‖projRatToCircle u‖ = 1`,
   respecting `ProjRat.Equiv`).
2. Aligns `projRatToCircle` cleanly with our actual `#085` / `GRH23` coordinates (`s = 1 ↦ 0`):
   - `cayleyUpperHalfToUnitDisk ((u.p : ℂ) / (2 * (u.q : ℂ))) = projRatToCircle u`
   - `mobiusUnitDiskU ((1/2 : ℂ) + Complex.I * ((u.p : ℂ) / (2 * (u.q : ℂ)))) = -projRatToCircle (MobiusZ2.negM.act u)`
3. Documents and proves the exact Möbius conjugation `pdf_fStrip_mobius_conjugation_to_085` relating
   an `s = 3/2`-centered chart `w_south(s) = (s - 3/2)/(s + 1/2)` to `#085`'s `u(s) = 1 - 1/s`
   (`w_south(s) = (3 * u(s) - 1) / (3 - u(s))`, sending `u = 0 ↦ -1/3`).
4. Transports `GRH60b` (`1/2500` South-Pole ball & `1/1820` crescent) and `GRH23` subdisk
   equivalence onto rational `ProjRat` critical-line samples.
-/

noncomputable section

-- ============================================================================
-- SECTION 1: COMPLEX UNIT-CIRCLE LIFT & WELL-DEFINEDNESS
-- ============================================================================

/-- Canonical lift of a pure-ℤ projective rational `[p : q] : ProjRat` onto `S¹ ⊂ ℂ`. -/
def projRatToCircle (u : ProjRat) : ℂ :=
  ((u.cayleyCone.xNum : ℂ) + Complex.I * (u.cayleyCone.yNum : ℂ)) / (u.cayleyCone.norm : ℂ)

private lemma cayleyCone_norm_pos_real (u : ProjRat) : (0 : ℝ) < (u.cayleyCone.norm : ℝ) := by
  have h : 0 < u.projNorm := projNorm_pos u
  change 0 < u.cayleyCone.norm at h
  exact_mod_cast h

theorem projRatToCircle_norm_eq_one (u : ProjRat) : ‖projRatToCircle u‖ = 1 := by
  unfold projRatToCircle
  have hnorm_pos : (0 : ℝ) < (u.cayleyCone.norm : ℝ) := cayleyCone_norm_pos_real u
  have hnorm_ne : (u.cayleyCone.norm : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
  have hpyth : (u.cayleyCone.xNum : ℝ) ^ 2 + (u.cayleyCone.yNum : ℝ) ^ 2 =
      (u.cayleyCone.norm : ℝ) ^ 2 := by
    exact_mod_cast cayleyCone_pythagoras u
  have hnsq : Complex.normSq ((u.cayleyCone.xNum : ℂ) + Complex.I * (u.cayleyCone.yNum : ℂ)) =
      (u.cayleyCone.norm : ℝ) ^ 2 := by
    rw [← Complex.ofReal_intCast u.cayleyCone.xNum, ← Complex.ofReal_intCast u.cayleyCone.yNum,
      Complex.normSq_apply]
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
    linarith
  have hnum_norm : ‖(u.cayleyCone.xNum : ℂ) + Complex.I * (u.cayleyCone.yNum : ℂ)‖ =
      (u.cayleyCone.norm : ℝ) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hnorm_pos.le, ← Complex.normSq_eq_norm_sq, hnsq]
  rw [norm_div, hnum_norm, ← Complex.ofReal_intCast u.cayleyCone.norm,
    Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']

theorem projRatToCircle_eq_of_equiv {u v : ProjRat} (h : u.Equiv v) :
    projRatToCircle u = projRatToCircle v := by
  unfold projRatToCircle
  have hu0 : (u.cayleyCone.norm : ℂ) ≠ 0 := by exact_mod_cast (cayleyCone_norm_pos_real u).ne'
  have hv0 : (v.cayleyCone.norm : ℂ) ≠ 0 := by exact_mod_cast (cayleyCone_norm_pos_real v).ne'
  obtain ⟨hx, hy⟩ := cayleyCone_equiv_scale u v h
  have hxC : (u.cayleyCone.xNum : ℂ) * (v.cayleyCone.norm : ℂ) =
      (v.cayleyCone.xNum : ℂ) * (u.cayleyCone.norm : ℂ) := by exact_mod_cast hx
  have hyC : (u.cayleyCone.yNum : ℂ) * (v.cayleyCone.norm : ℂ) =
      (v.cayleyCone.yNum : ℂ) * (u.cayleyCone.norm : ℂ) := by exact_mod_cast hy
  rw [div_eq_div_iff hu0 hv0]
  linear_combination hxC + Complex.I * hyC

-- ============================================================================
-- SECTION 2: `#085` CRITICAL-LINE COINCIDENCE & MÖBIUS CONJUGATION TO `w_south`
-- ============================================================================

private lemma projRat_denom_nonzero_complex (u : ProjRat) (hq : u.q ≠ 0) :
    (u.q : ℂ) + Complex.I * (u.p : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre
  exact hq hre

/-- **Exact `#085` / `GRH23` Critical-Line Coincidence (`t = p / (2 q)`):**
    Under `cayleyUpperHalfToUnitDisk z = ((1/2) * I - z) / ((1/2) * I + z)` (`s = 1 ↦ 0`),
    every rational `z = p / (2q)` maps identically to `projRatToCircle [p : q]`. -/
theorem cayleyUpperHalfToUnitDisk_at_half_rat (u : ProjRat) (hq : u.q ≠ 0) :
    cayleyUpperHalfToUnitDisk ((u.p : ℂ) / (2 * (u.q : ℂ))) = projRatToCircle u := by
  unfold cayleyUpperHalfToUnitDisk projRatToCircle ProjRat.cayleyCone
  dsimp only
  have hqC : (u.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hnormC : ((u.q ^ 2 + u.p ^ 2 : ℤ) : ℂ) ≠ 0 := by
    have h0 := projNorm_pos u
    unfold ProjRat.projNorm at h0
    exact_mod_cast (by linarith only [h0] : u.q ^ 2 + u.p ^ 2 ≠ 0)
  have hden1 : (1 / 2 : ℂ) * Complex.I + (u.p : ℂ) / (2 * (u.q : ℂ)) ≠ 0 := by
    intro h0
    have hmul : Complex.I * (u.q : ℂ) + (u.p : ℂ) = 0 := by
      calc Complex.I * (u.q : ℂ) + (u.p : ℂ)
          = (2 * (u.q : ℂ)) * ((1 / 2 : ℂ) * Complex.I + (u.p : ℂ) / (2 * (u.q : ℂ))) := by
              field_simp [hqC]
        _ = 0 := by rw [h0, mul_zero]
    have him := congrArg Complex.im hmul
    simp at him
    exact hq him
  rw [div_eq_div_iff hden1 hnormC]
  have h2q : (2 * (u.q : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hqC
  apply mul_right_cancel₀ h2q
  push_cast
  have hL : ((1 / 2 : ℂ) * Complex.I - (u.p : ℂ) / (2 * (u.q : ℂ))) * ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2) *
      (2 * (u.q : ℂ)) = (Complex.I * (u.q : ℂ) - (u.p : ℂ)) * ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2) := by
    field_simp [hqC]
  have hR : ((u.q : ℂ) ^ 2 - (u.p : ℂ) ^ 2 + Complex.I * (2 * (u.q : ℂ) * (u.p : ℂ))) *
      ((1 / 2 : ℂ) * Complex.I + (u.p : ℂ) / (2 * (u.q : ℂ))) * (2 * (u.q : ℂ)) =
      ((u.q : ℂ) ^ 2 - (u.p : ℂ) ^ 2 + Complex.I * (2 * (u.q : ℂ) * (u.p : ℂ))) *
        (Complex.I * (u.q : ℂ) + (u.p : ℂ)) := by
    field_simp [hqC]
  rw [hL, hR]
  calc (Complex.I * (u.q : ℂ) - (u.p : ℂ)) * ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2)
      = (Complex.I * (u.q : ℂ) - (u.p : ℂ)) * ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2) +
          2 * (u.q : ℂ) ^ 2 * (u.p : ℂ) * (Complex.I ^ 2 + 1) := by rw [Complex.I_sq]; ring
    _ = ((u.q : ℂ) ^ 2 - (u.p : ℂ) ^ 2 + Complex.I * (2 * (u.q : ℂ) * (u.p : ℂ))) *
          (Complex.I * (u.q : ℂ) + (u.p : ℂ)) := by ring

/-- **Exact `#085` Critical-Line Coordinate (`u(s) = 1 - 1/s`):**
    At `s = 1/2 + i * (p / (2q))`, `mobiusUnitDiskU s = -projRatToCircle (MobiusZ2.negM.act u)`,
    matching `s = 1/2 ↦ -1`, `u = oneP ↦ +I`, and `s = ∞ ↦ +1`. -/
theorem mobiusUnitDiskU_criticalLine_eq_neg_projRatToCircle (u : ProjRat) (hq : u.q ≠ 0) :
    mobiusUnitDiskU ((1 / 2 : ℂ) + Complex.I * ((u.p : ℂ) / (2 * (u.q : ℂ)))) =
      -projRatToCircle (MobiusZ2.negM.act u) := by
  unfold mobiusUnitDiskU projRatToCircle MobiusZ2.negM MobiusZ2.act ProjRat.cayleyCone
  dsimp only
  have hqC : (u.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hnormC : (((0 * u.p + 1 * u.q) ^ 2 + (-1 * u.p + 0 * u.q) ^ 2 : ℤ) : ℂ) ≠ 0 := by
    have h0 := projNorm_pos (MobiusZ2.negM.act u)
    unfold ProjRat.projNorm MobiusZ2.negM MobiusZ2.act at h0
    dsimp only at h0
    exact_mod_cast (by linarith only [h0] : (0 * u.p + 1 * u.q) ^ 2 + (-1 * u.p + 0 * u.q) ^ 2 ≠ 0)
  have hden : (u.q : ℂ) + Complex.I * (u.p : ℂ) ≠ 0 := projRat_denom_nonzero_complex u hq
  have hs0 : (1 / 2 : ℂ) + Complex.I * ((u.p : ℂ) / (2 * (u.q : ℂ))) ≠ 0 := by
    intro h0
    have hmul : (u.q : ℂ) + Complex.I * (u.p : ℂ) = 0 := by
      calc (u.q : ℂ) + Complex.I * (u.p : ℂ)
          = (2 * (u.q : ℂ)) * ((1 / 2 : ℂ) + Complex.I * ((u.p : ℂ) / (2 * (u.q : ℂ)))) := by
              field_simp [hqC]
        _ = 0 := by rw [h0, mul_zero]
    exact hden hmul
  have hinv_eq : (1 : ℂ) / ((1 / 2 : ℂ) + Complex.I * ((u.p : ℂ) / (2 * (u.q : ℂ)))) =
      (2 * (u.q : ℂ)) / ((u.q : ℂ) + Complex.I * (u.p : ℂ)) := by
    rw [div_eq_div_iff hs0 hden]
    field_simp [hqC]
  rw [hinv_eq, ← neg_div, eq_div_iff hnormC]
  apply mul_right_cancel₀ hden
  push_cast
  have hL : (1 - 2 * (u.q : ℂ) / ((u.q : ℂ) + Complex.I * (u.p : ℂ))) *
      ((0 * (u.p : ℂ) + 1 * (u.q : ℂ)) ^ 2 + (-1 * (u.p : ℂ) + 0 * (u.q : ℂ)) ^ 2) *
      ((u.q : ℂ) + Complex.I * (u.p : ℂ)) =
      (Complex.I * (u.p : ℂ) - (u.q : ℂ)) * ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2) := by
    field_simp [hden]; ring
  have hR : -((0 * (u.p : ℂ) + 1 * (u.q : ℂ)) ^ 2 - (-1 * (u.p : ℂ) + 0 * (u.q : ℂ)) ^ 2 +
      Complex.I * (2 * (0 * (u.p : ℂ) + 1 * (u.q : ℂ)) * (-1 * (u.p : ℂ) + 0 * (u.q : ℂ)))) *
      ((u.q : ℂ) + Complex.I * (u.p : ℂ)) =
      -((u.q : ℂ) ^ 2 - (u.p : ℂ) ^ 2 - Complex.I * (2 * (u.q : ℂ) * (u.p : ℂ))) *
        ((u.q : ℂ) + Complex.I * (u.p : ℂ)) := by ring
  rw [hL, hR]
  calc (Complex.I * (u.p : ℂ) - (u.q : ℂ)) * ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2)
      = (Complex.I * (u.p : ℂ) - (u.q : ℂ)) * ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2) +
          2 * (u.q : ℂ) * (u.p : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by rw [Complex.I_sq]; ring
    _ = -((u.q : ℂ) ^ 2 - (u.p : ℂ) ^ 2 - Complex.I * (2 * (u.q : ℂ) * (u.p : ℂ))) *
          ((u.q : ℂ) + Complex.I * (u.p : ℂ)) := by ring

/-- **Explicit Möbius Conjugation Fixing the PDF `s = 3/2` Chart Mismatch:**
    The PDF's `w_south(s) = (s - 3/2) / (s + 1/2)` (sending `s = 3/2 ↦ 0` and `s = 1 ↦ -1/3`)
    differs from our Stage 10 `#085` chart `u(s) = 1 - 1/s` (`s = 1 ↦ 0`) by the exact
    automorphism `u ↦ (3 * u - 1) / (3 - u)`. -/
theorem pdf_fStrip_mobius_conjugation_to_085 {s : ℂ} (hs0 : s ≠ 0) (hs_half : s + 1 / 2 ≠ 0) :
    (s - 3 / 2) / (s + 1 / 2) = (3 * mobiusUnitDiskU s - 1) / (3 - mobiusUnitDiskU s) ∧
    (s = 1 → (s - 3 / 2) / (s + 1 / 2) = -1 / 3 ∧ mobiusUnitDiskU s = 0) := by
  have hden2 : 3 - mobiusUnitDiskU s ≠ 0 := by
    intro h0
    unfold mobiusUnitDiskU at h0
    have hmul0 : (3 - (1 - 1 / s)) * s = 0 := by rw [h0, zero_mul]
    have this : 2 * s + 1 = 0 := by
      calc 2 * s + 1 = (3 - (1 - 1 / s)) * s := by field_simp [hs0]; ring
        _ = 0 := hmul0
    exact hs_half (by linear_combination this / 2)
  refine ⟨?_, fun hs1 => ?_⟩
  · unfold mobiusUnitDiskU at hden2 ⊢
    rw [div_eq_div_iff hs_half hden2]
    field_simp [hs0]; ring
  · rw [hs1]; unfold mobiusUnitDiskU; norm_num

-- ============================================================================
-- SECTION 3: TRANSPORT TO `GRH60b` (`1/2500` BALL) & `GRH23` BOUNDARY
-- ============================================================================

/-- **Transport onto `GRH60b` (`1/2500` South-Pole Ball) & `GRH23` Rational Boundary:**
    1. Every `ProjRat` lifts to `S¹ ⊂ ℂ` with `‖projRatToCircle u‖ = 1`.
    2. For `Re(s) = 1/2` rational points `s = 1/2 + i * (p / (2q))`, `mobiusUnitDiskU s` lands
       on the unit circle at `-projRatToCircle (negM.act u)` (and is strictly outside the
       unconditional `GRH60b` `1/2500` zero-free South-Pole disk `Metric.ball 0 (1 / 2500)`). -/
theorem projRat_grh60b_tight_2500_ball_and_hb_transport :
    (∀ u ∈ Metric.ball (0 : ℂ) (1 / 2500), xiUnitDiskH u ≠ 0) ∧
    (∀ u : ProjRat, u.q ≠ 0 →
      ‖mobiusUnitDiskU ((1 / 2 : ℂ) + Complex.I * ((u.p : ℂ) / (2 * (u.q : ℂ))))‖ = 1 ∧
      mobiusUnitDiskU ((1 / 2 : ℂ) + Complex.I * ((u.p : ℂ) / (2 * (u.q : ℂ)))) ∉
        Metric.ball (0 : ℂ) (1 / 2500)) ∧
    (∀ t : ℝ, (1 / 2 : ℂ) + Complex.I * t ≠ 0 →
      ‖cayleyUpperHalfToUnitDisk (t : ℂ)‖ = 1) := by
  refine ⟨xiUnitDiskH_hemisphere_crescent_zero_free_tight_1820.2.1, fun u hq => ?_, fun t _ => ?_⟩
  · have heq := mobiusUnitDiskU_criticalLine_eq_neg_projRatToCircle u hq
    have hnorm : ‖mobiusUnitDiskU ((1 / 2 : ℂ) + Complex.I * ((u.p : ℂ) / (2 * (u.q : ℂ))))‖ = 1 := by
      rw [heq, norm_neg, projRatToCircle_norm_eq_one]
    refine ⟨hnorm, fun hmem => ?_⟩
    rw [Metric.mem_ball, dist_zero_right, hnorm] at hmem
    norm_num at hmem
  · unfold cayleyUpperHalfToUnitDisk
    have hden_ne : (1 / 2 : ℂ) * Complex.I + (t : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    have hnorm : ‖(1 / 2 : ℂ) * Complex.I - (t : ℂ)‖ = ‖(1 / 2 : ℂ) * Complex.I + (t : ℂ)‖ := by
      have hconj : starRingEnd ℂ ((1 / 2 : ℂ) * Complex.I + (t : ℂ)) = -((1 / 2 : ℂ) * Complex.I - (t : ℂ)) := by
        simp [Complex.ext_iff]
      calc ‖(1 / 2 : ℂ) * Complex.I - (t : ℂ)‖
          = ‖-((1 / 2 : ℂ) * Complex.I - (t : ℂ))‖ := (norm_neg _).symm
        _ = ‖starRingEnd ℂ ((1 / 2 : ℂ) * Complex.I + (t : ℂ))‖ := by rw [hconj]
        _ = ‖(1 / 2 : ℂ) * Complex.I + (t : ℂ)‖ := Complex.norm_conj _
    rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hden_ne)]

end

end

#print axioms projRatToCircle_norm_eq_one
#print axioms projRatToCircle_eq_of_equiv
#print axioms cayleyUpperHalfToUnitDisk_at_half_rat
#print axioms mobiusUnitDiskU_criticalLine_eq_neg_projRatToCircle
#print axioms pdf_fStrip_mobius_conjugation_to_085
#print axioms projRat_grh60b_tight_2500_ball_and_hb_transport

end ExactFlickerTheorem.RiemannHypothesis.Research.ProjRatHemisphereBridge
