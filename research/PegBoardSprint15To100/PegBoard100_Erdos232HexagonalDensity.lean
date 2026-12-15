import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option autoImplicit false

/-!
# Peg Board Point #100 — Erdős Problem 232 (Moser Hexagonal Lower Bound `π / (8 √3) ≤ m₁`)

Unconditional Lean 4.36 proof of `Erdos232.erdos_232.variants.hexagonal_lower_bound` from
`FormalConjectures/ErdosProblems/232.lean`:

  `theorem erdos_232.variants.hexagonal_lower_bound : Real.pi / (8 * Real.sqrt 3) ≤ m₁`

Proof (Moser's hexagonal disk packing + fundamental-parallelogram cover):
1. Define the linear map `T : ℝ² →ₗ[ℝ] ℝ²` sending `(s, t)` to `(2*s + t, √3 * t)` of determinant
   `2 * √3`, and the hexagonal lattice `L (a, b) := T (a, b)` for `(a, b) ∈ ℤ × ℤ`.
2. For `(a, b) ≠ (0, 0)`, `‖L (a, b)‖^2 = (2*a + b)^2 + 3*b^2 ≥ 4`, so distinct lattice points
   are at distance `≥ 2`.
3. Take `A := ⋃ z : ℤ × ℤ, Metric.ball (L z) (1 / 2)`. Then `A` is open (hence `NullMeasurableSet`)
   and `UnitDistanceAvoiding` (points in the same ball have distance `< 1`, while points in
   distinct balls have distance `> 2 - 1/2 - 1/2 = 1`).
4. Let `P := T '' ([0, 1) × [0, 1))`; then `volume P = ENNReal.ofReal (2 * √3)`, every `y ∈ P`
   satisfies `‖y‖ < 4`, and the translates `L z + P` cover `ℝ²`.
5. For `R > 5`, let `S_R` be the finite set of lattice points whose tile `L z + P` meets
   `Metric.ball 0 (R - 5)`. Comparing `volume (ball 0 (R - 5)) ≤ S_R.card * volume P` with the
   disjoint balls `ball (L z) (1/2) ⊆ A ∩ ball 0 R` gives
   `ballDensity A R ≥ (π / (8 * √3)) * ((R - 5) / R)^2 → π / (8 * √3)` as `R → ∞`.
6. Hence `π / (8 * √3) ≤ upperDensity A ≤ m₁`.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos214

open scoped EuclideanGeometry

/-- Colouring the points of `S` blue and the points of `Sᶜ` red gives a red/blue colouring of
$\mathbb{R}^2$; it is unit-distance-avoiding if no two blue points are distance $1$ apart. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

end Erdos214

open Filter MeasureTheory
open scoped EuclideanGeometry

namespace Erdos232

/-- The proportion $\lambda(A \cap B_R) / \lambda(B_R)$ of the open ball $B_R$ of radius `R`
centred at the origin that is occupied by `A`. -/
noncomputable def ballDensity (A : Set ℝ²) (R : ℝ) : ℝ :=
  (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : ℝ²) R)).toReal

/-- The upper density $\overline{\delta}(A) = \limsup_{R \to \infty} \lambda(A \cap B_R) /
\lambda(B_R)$. -/
noncomputable def upperDensity (A : Set ℝ²) : ℝ :=
  limsup (ballDensity A) atTop

/-- $m_1 = \sup \overline{\delta}(A)$, where $A$ ranges over the Lebesgue measurable subsets of
$\mathbb{R}^2$ without two points at distance $1$. -/
noncomputable def m₁ : ℝ :=
  sSup {d : ℝ | ∃ A : Set ℝ², NullMeasurableSet A volume ∧
    Erdos214.UnitDistanceAvoiding A ∧ upperDensity A = d}

section HexagonalPacking

private noncomputable def hexMap : ℝ² →ₗ[ℝ] ℝ² where
  toFun x := WithLp.toLp 2 ![2 * x 0 + x 1, Real.sqrt 3 * x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma hexMap_apply_zero (x : ℝ²) : (hexMap x) 0 = 2 * x 0 + x 1 := rfl
private lemma hexMap_apply_one (x : ℝ²) : (hexMap x) 1 = Real.sqrt 3 * x 1 := rfl

private lemma det_hexMap : LinearMap.det hexMap = 2 * Real.sqrt 3 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  rw [Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b hexMap 0 0 = 2 := by
    simp [LinearMap.toMatrix_apply, b, hexMap]
  have h01 : LinearMap.toMatrix b b hexMap 0 1 = 1 := by
    simp [LinearMap.toMatrix_apply, b, hexMap]
  have h10 : LinearMap.toMatrix b b hexMap 1 0 = 0 := by
    simp [LinearMap.toMatrix_apply, b, hexMap]
  have h11 : LinearMap.toMatrix b b hexMap 1 1 = Real.sqrt 3 := by
    simp [LinearMap.toMatrix_apply, b, hexMap]
  rw [h00, h01, h10, h11]
  ring

private noncomputable def hexLat (z : ℤ × ℤ) : ℝ² :=
  hexMap (WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)])

private lemma hexLat_apply_zero (z : ℤ × ℤ) :
    (hexLat z) 0 = 2 * (z.1 : ℝ) + (z.2 : ℝ) := rfl

private lemma hexLat_apply_one (z : ℤ × ℤ) :
    (hexLat z) 1 = Real.sqrt 3 * (z.2 : ℝ) := rfl

private lemma hexLat_sub (z₁ z₂ : ℤ × ℤ) :
    hexLat z₁ - hexLat z₂ = hexLat (z₁.1 - z₂.1, z₁.2 - z₂.2) := by
  ext i
  fin_cases i
  · change (hexLat z₁) 0 - (hexLat z₂) 0 = (hexLat (z₁.1 - z₂.1, z₁.2 - z₂.2)) 0
    rw [hexLat_apply_zero, hexLat_apply_zero, hexLat_apply_zero]
    push_cast
    ring
  · change (hexLat z₁) 1 - (hexLat z₂) 1 = (hexLat (z₁.1 - z₂.1, z₁.2 - z₂.2)) 1
    rw [hexLat_apply_one, hexLat_apply_one, hexLat_apply_one]
    push_cast
    ring

private lemma hexLat_norm_sq_ge_four {z : ℤ × ℤ} (hz : z ≠ (0, 0)) :
    4 ≤ ‖hexLat z‖ ^ 2 := by
  have hnorm : ‖hexLat z‖ ^ 2 = (2 * (z.1 : ℝ) + (z.2 : ℝ)) ^ 2 + 3 * (z.2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hexLat_apply_zero, hexLat_apply_one, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hnorm]
  have hint : (4 : ℤ) ≤ (2 * z.1 + z.2) ^ 2 + 3 * z.2 ^ 2 := by
    by_cases hb : z.2 = 0
    · have ha : z.1 ≠ 0 := fun h => hz (Prod.ext h hb)
      have ha1 : (1 : ℤ) ≤ |z.1| := Int.one_le_abs ha
      have ha2 : (1 : ℤ) ≤ z.1 ^ 2 := by nlinarith [sq_abs z.1]
      rw [hb]
      nlinarith
    · have hb1 : (1 : ℤ) ≤ |z.2| := Int.one_le_abs hb
      have hb2 : (1 : ℤ) ≤ z.2 ^ 2 := by nlinarith [sq_abs z.2]
      by_cases h2ab : 2 * z.1 + z.2 = 0
      · have hbeven : z.2 = -2 * z.1 := by linarith
        have ha : z.1 ≠ 0 := fun h => hb (by rw [hbeven, h]; ring)
        have ha1 : (1 : ℤ) ≤ |z.1| := Int.one_le_abs ha
        have ha2 : (1 : ℤ) ≤ z.1 ^ 2 := by nlinarith [sq_abs z.1]
        rw [h2ab, hbeven]
        nlinarith
      · have h1 : (1 : ℤ) ≤ |2 * z.1 + z.2| := Int.one_le_abs h2ab
        have h2 : (1 : ℤ) ≤ (2 * z.1 + z.2) ^ 2 := by nlinarith [sq_abs (2 * z.1 + z.2)]
        nlinarith
  exact_mod_cast hint

private lemma two_le_dist_hexLat {z₁ z₂ : ℤ × ℤ} (hne : z₁ ≠ z₂) :
    2 ≤ dist (hexLat z₁) (hexLat z₂) := by
  have hsub_ne : (z₁.1 - z₂.1, z₁.2 - z₂.2) ≠ (0, 0) := by
    intro h
    have h1 : z₁.1 - z₂.1 = 0 := congrArg Prod.fst h
    have h2 : z₁.2 - z₂.2 = 0 := congrArg Prod.snd h
    exact hne (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
  have hsq : 4 ≤ dist (hexLat z₁) (hexLat z₂) ^ 2 := by
    rw [dist_eq_norm, hexLat_sub]
    exact hexLat_norm_sq_ge_four hsub_ne
  nlinarith [dist_nonneg (x := hexLat z₁) (y := hexLat z₂)]

private noncomputable def hexPacking : Set ℝ² :=
  ⋃ z : ℤ × ℤ, Metric.ball (hexLat z) (1 / 2)

private lemma hexPacking_nullMeasurable : NullMeasurableSet hexPacking volume :=
  (isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet.nullMeasurableSet

private lemma hexPacking_unitDistanceAvoiding : Erdos214.UnitDistanceAvoiding hexPacking := by
  intro x hx y hy
  simp only [hexPacking, Set.mem_iUnion, Metric.mem_ball] at hx hy
  rcases hx with ⟨z₁, hz₁⟩
  rcases hy with ⟨z₂, hz₂⟩
  by_cases hEq : z₁ = z₂
  · subst hEq
    have hlt : dist x y < 1 := by
      have htri := dist_triangle x (hexLat z₁) y
      rw [dist_comm (hexLat z₁) y] at htri
      linarith
    exact ne_of_lt hlt
  · have hge2 : 2 ≤ dist (hexLat z₁) (hexLat z₂) := two_le_dist_hexLat hEq
    have hgt : 1 < dist x y := by
      have h1 := dist_triangle (hexLat z₁) x (hexLat z₂)
      have h2 := dist_triangle x y (hexLat z₂)
      rw [dist_comm (hexLat z₁) x] at h1
      linarith
    exact ne_of_gt hgt

private def unitSquare : Set ℝ² :=
  {x : ℝ² | x 0 ∈ Set.Ico (0 : ℝ) 1 ∧ x 1 ∈ Set.Ico (0 : ℝ) 1}

private lemma volume_unitSquare : volume unitSquare = 1 := by
  have hpre : (WithLp.toLp 2) ⁻¹' unitSquare = Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) := by
    ext f
    simp only [Set.mem_preimage, unitSquare, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
    · intro h
      exact ⟨h 0, h 1⟩
  have hmeas : MeasurableSet unitSquare := by
    have h0 : MeasurableSet {x : ℝ² | x 0 ∈ Set.Ico (0 : ℝ) 1} :=
      measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    have h1 : MeasurableSet {x : ℝ² | x 1 ∈ Set.Ico (0 : ℝ) 1} :=
      measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    exact h0.inter h1
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet, hpre,
    volume_pi_pi]
  simp [Real.volume_Ico]

private noncomputable def fundCell : Set ℝ² :=
  hexMap '' unitSquare

private lemma volume_fundCell : volume fundCell = ENNReal.ofReal (2 * Real.sqrt 3) := by
  unfold fundCell
  rw [Measure.addHaar_image_linearMap volume hexMap unitSquare, det_hexMap, volume_unitSquare,
    mul_one, abs_of_pos (by positivity)]

private lemma norm_lt_four_of_mem_fundCell {y : ℝ²} (hy : y ∈ fundCell) : ‖y‖ < 4 := by
  rcases hy with ⟨x, ⟨⟨hx0lo, hx0hi⟩, ⟨hx1lo, hx1hi⟩⟩, rfl⟩
  have hsq : ‖hexMap x‖ ^ 2 < 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hexMap_apply_zero, hexMap_apply_one, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  nlinarith [norm_nonneg (hexMap x)]

private lemma exists_tile_cover (x : ℝ²) :
    ∃ z : ℤ × ℤ, ∃ y ∈ fundCell,
      x = hexLat z + y ∧
      (z.2 : ℝ) ≤ x 1 / Real.sqrt 3 ∧ x 1 / Real.sqrt 3 < (z.2 : ℝ) + 1 ∧
      (z.1 : ℝ) ≤ (x 0 - x 1 / Real.sqrt 3) / 2 ∧
        (x 0 - x 1 / Real.sqrt 3) / 2 < (z.1 : ℝ) + 1 := by
  let u1 : ℝ := x 1 / Real.sqrt 3
  let u0 : ℝ := (x 0 - u1) / 2
  let b : ℤ := Int.floor u1
  let a : ℤ := Int.floor u0
  let r0 : ℝ := u0 - (a : ℝ)
  let r1 : ℝ := u1 - (b : ℝ)
  have hr0 : r0 ∈ Set.Ico (0 : ℝ) 1 := by
    exact ⟨sub_nonneg.mpr (Int.floor_le u0), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u0)⟩
  have hr1 : r1 ∈ Set.Ico (0 : ℝ) 1 := by
    exact ⟨sub_nonneg.mpr (Int.floor_le u1), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u1)⟩
  let rPt : ℝ² := WithLp.toLp 2 ![r0, r1]
  have hrPt_mem : rPt ∈ unitSquare := ⟨by simpa [rPt] using hr0, by simpa [rPt] using hr1⟩
  refine ⟨(a, b), hexMap rPt, ⟨rPt, hrPt_mem, rfl⟩, ?_,
    Int.floor_le u1, Int.lt_floor_add_one u1, Int.floor_le u0, Int.lt_floor_add_one u0⟩
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i
  fin_cases i
  · change x 0 = (hexLat (a, b)) 0 + (hexMap rPt) 0
    rw [hexLat_apply_zero, hexMap_apply_zero]
    change x 0 = 2 * (a : ℝ) + (b : ℝ) + (2 * r0 + r1)
    simp only [r0, r1, u0]
    ring
  · change x 1 = (hexLat (a, b)) 1 + (hexMap rPt) 1
    rw [hexLat_apply_one, hexMap_apply_one]
    change x 1 = Real.sqrt 3 * (b : ℝ) + Real.sqrt 3 * r1
    simp only [r1, u1]
    field_simp [hsqrt3_ne]
    ring

private lemma ballDensity_bounds (A : Set ℝ²) (R : ℝ) :
    0 ≤ ballDensity A R ∧ ballDensity A R ≤ 1 := by
  unfold ballDensity
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  by_cases h0 : (volume (Metric.ball (0 : ℝ²) R)).toReal = 0
  · rw [h0, div_zero]
    norm_num
  · have hpos : 0 < (volume (Metric.ball (0 : ℝ²) R)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos]
    have hfin : volume (Metric.ball (0 : ℝ²) R) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball_fin_two]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    exact ENNReal.toReal_mono hfin (measure_mono Set.inter_subset_right)

private lemma ballDensity_hexPacking_lower {R : ℝ} (hR : 5 < R) :
    (Real.pi / (8 * Real.sqrt 3)) * ((R - 5) / R) ^ 2 ≤ ballDensity hexPacking R := by
  classical
  let M : ℤ := (Nat.ceil R : ℤ) + 2
  let box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  let S : Finset (ℤ × ℤ) :=
    box.filter fun z => ∃ y ∈ fundCell, hexLat z + y ∈ Metric.ball (0 : ℝ²) (R - 5)
  have hcover : Metric.ball (0 : ℝ²) (R - 5) ⊆ ⋃ z ∈ S, (fun y => hexLat z + y) '' fundCell := by
    intro x hx
    obtain ⟨z, y, hy, hx_eq, hb_lo, hb_hi, ha_lo, ha_hi⟩ := exists_tile_cover x
    have hnormx : ‖x‖ < R - 5 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx0_abs : |x 0| < R := by
      have h := PiLp.norm_apply_le x (0 : Fin 2)
      rw [Real.norm_eq_abs] at h
      linarith
    have hx1_abs : |x 1| < R := by
      have h := PiLp.norm_apply_le x (1 : Fin 2)
      rw [Real.norm_eq_abs] at h
      linarith
    have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
      have h1 : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hu1_abs : |x 1 / Real.sqrt 3| < R := by
      have hs3_pos : 0 < Real.sqrt 3 := by linarith
      rw [abs_div, abs_of_pos hs3_pos]
      exact lt_of_le_of_lt (div_le_self (abs_nonneg (x 1)) (le_of_lt hsqrt3_gt1)) hx1_abs
    have hu0_abs : |(x 0 - x 1 / Real.sqrt 3) / 2| < R := by
      have h1 : |x 0 - x 1 / Real.sqrt 3| ≤ |x 0| + |x 1 / Real.sqrt 3| := abs_sub _ _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have hMR : R + 2 ≤ (M : ℝ) := by
      simp only [M, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      linarith
    have hz_in_box : z ∈ box := by
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      have ha_lo' : (-M : ℝ) ≤ (z.1 : ℝ) := by
        have := (abs_lt.mp hu0_abs).1
        linarith
      have ha_hi' : (z.1 : ℝ) ≤ (M : ℝ) := by
        have := (abs_lt.mp hu0_abs).2
        linarith
      have hb_lo' : (-M : ℝ) ≤ (z.2 : ℝ) := by
        have := (abs_lt.mp hu1_abs).1
        linarith
      have hb_hi' : (z.2 : ℝ) ≤ (M : ℝ) := by
        have := (abs_lt.mp hu1_abs).2
        linarith
      exact ⟨⟨by exact_mod_cast ha_lo', by exact_mod_cast ha_hi'⟩,
        ⟨by exact_mod_cast hb_lo', by exact_mod_cast hb_hi'⟩⟩
    have hz_in_S : z ∈ S := Finset.mem_filter.mpr ⟨hz_in_box, y, hy, hx_eq ▸ hx⟩
    exact Set.mem_biUnion hz_in_S ⟨y, hy, hx_eq.symm⟩
  -- Volume lower bound on S.card
  have hvol_cover :
      ENNReal.ofReal (R - 5) ^ 2 * ENNReal.ofReal Real.pi ≤
        (S.card : ENNReal) * ENNReal.ofReal (2 * Real.sqrt 3) := by
    have h1 := measure_mono (μ := volume) hcover
    rw [EuclideanSpace.volume_ball_fin_two] at h1
    have h2 : volume (⋃ z ∈ S, (fun y => hexLat z + y) '' fundCell) ≤
        ∑ z ∈ S, volume ((fun y => hexLat z + y) '' fundCell) :=
      measure_biUnion_finset_le S _
    have htrans : ∀ z : ℤ × ℤ,
        volume ((fun y => hexLat z + y) '' fundCell) = ENNReal.ofReal (2 * Real.sqrt 3) := by
      intro z
      have himg : (fun y => hexLat z + y) '' fundCell = (fun y => -hexLat z + y) ⁻¹' fundCell := by
        ext w
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hw
          exact ⟨-hexLat z + w, hw, by abel⟩
      rw [himg, measure_preimage_add, volume_fundCell]
    simp_rw [htrans, Finset.sum_const, nsmul_eq_mul] at h2
    exact le_trans h1 h2
  -- Disjoint balls inside hexPacking ∩ Metric.ball 0 R
  have hballs_sub :
      (⋃ z ∈ S, Metric.ball (hexLat z) (1 / 2)) ⊆ hexPacking ∩ Metric.ball (0 : ℝ²) R := by
    intro w hw
    simp only [Set.mem_iUnion, Metric.mem_ball] at hw
    rcases hw with ⟨z, hzS, hwz⟩
    refine ⟨Set.mem_iUnion.mpr ⟨z, hwz⟩, ?_⟩
    obtain ⟨y, hyP, hyBall⟩ := (Finset.mem_filter.mp hzS).2
    have hnorm_y : ‖y‖ < 4 := norm_lt_four_of_mem_fundCell hyP
    have hnorm_zy : ‖hexLat z + y‖ < R - 5 := by simpa [Metric.mem_ball, dist_zero_right] using hyBall
    have hnorm_z : ‖hexLat z‖ < R - 1 := by
      have htri : ‖hexLat z‖ ≤ ‖hexLat z + y‖ + ‖y‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (hexLat z + y) y
      linarith
    rw [Metric.mem_ball, dist_zero_right]
    have htri2 : ‖w‖ ≤ dist w (hexLat z) + ‖hexLat z‖ := by
      rw [dist_eq_norm]
      simpa [sub_add_cancel] using norm_add_le (w - hexLat z) (hexLat z)
    linarith
  have hballs_disj :
      Set.PairwiseDisjoint (S : Set (ℤ × ℤ)) (fun z => Metric.ball (hexLat z) (1 / 2)) := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw1 hw2
    simp only [Metric.mem_ball] at hw1 hw2
    have hge2 := two_le_dist_hexLat hne
    have htri := dist_triangle (hexLat z₁) w (hexLat z₂)
    rw [dist_comm (hexLat z₁) w] at htri
    linarith
  have hvol_pack :
      (S.card : ENNReal) * (ENNReal.ofReal (1 / 2) ^ 2 * ENNReal.ofReal Real.pi) ≤
        volume (hexPacking ∩ Metric.ball (0 : ℝ²) R) := by
    have h1 := measure_mono (μ := volume) hballs_sub
    rw [measure_biUnion_finset hballs_disj (fun _ _ => Metric.isOpen_ball.measurableSet)] at h1
    simp_rw [EuclideanSpace.volume_ball_fin_two, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  -- Convert ENNReal inequalities to ℝ
  have hR5_pos : 0 < R - 5 := sub_pos.mpr hR
  have hR_pos : 0 < R := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hScard_R :
      ((R - 5) ^ 2 * Real.pi) / (2 * Real.sqrt 3) ≤ (S.card : ℝ) := by
    have hne : (S.card : ENNReal) * ENNReal.ofReal (2 * Real.sqrt 3) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.card) ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hne hvol_cover
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hR5_pos),
      ENNReal.toReal_ofReal (le_of_lt hpi_pos), ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at hto
    rw [div_le_iff₀ (by positivity)]
    exact hto
  have hfin_ball : volume (Metric.ball (0 : ℝ²) R) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hfin_inter : volume (hexPacking ∩ Metric.ball (0 : ℝ²) R) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_ball (measure_mono Set.inter_subset_right)
  have hpack_R :
      (S.card : ℝ) * ((1 / 4 : ℝ) * Real.pi) ≤ (volume (hexPacking ∩ Metric.ball (0 : ℝ²) R)).toReal := by
    have hto := ENNReal.toReal_mono hfin_inter hvol_pack
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (le_of_lt hpi_pos)] at hto
    have h14 : ((1 / 2 : ℝ) ^ 2 * Real.pi) = (1 / 4 : ℝ) * Real.pi := by ring
    rwa [h14] at hto
  have hball_R : (volume (Metric.ball (0 : ℝ²) R)).toReal = R ^ 2 * Real.pi := by
    rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (le_of_lt hR_pos), ENNReal.toReal_ofReal (le_of_lt hpi_pos)]
  unfold ballDensity
  rw [hball_R, le_div_iff₀ (mul_pos (sq_pos_of_pos hR_pos) hpi_pos)]
  have hstep1 :
      (((R - 5) ^ 2 * Real.pi) / (2 * Real.sqrt 3)) * ((1 / 4 : ℝ) * Real.pi) ≤
        (S.card : ℝ) * ((1 / 4 : ℝ) * Real.pi) :=
    mul_le_mul_of_nonneg_right hScard_R (by positivity)
  have hstep2 :
      (Real.pi / (8 * Real.sqrt 3)) * ((R - 5) / R) ^ 2 * (R ^ 2 * Real.pi) =
        (((R - 5) ^ 2 * Real.pi) / (2 * Real.sqrt 3)) * ((1 / 4 : ℝ) * Real.pi) := by
    have hRne : R ≠ 0 := ne_of_gt hR_pos
    have hs3ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3_pos
    field_simp [hRne, hs3ne]
    ring
  linarith

private lemma lower_le_upperDensity_hexPacking :
    Real.pi / (8 * Real.sqrt 3) ≤ upperDensity hexPacking := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (ballDensity hexPacking) :=
    ⟨1, eventually_map.mpr (Filter.Eventually.of_forall fun R => (ballDensity_bounds hexPacking R).2)⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (ballDensity hexPacking) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun R => (ballDensity_bounds hexPacking R).1)⟩
  have _ := hbdd_ge
  set L := Real.pi / (8 * Real.sqrt 3)
  have hL_pos : 0 < L := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hR_ev : ∀ᶠ R : ℝ in atTop, L - ε ≤ ballDensity hexPacking R := by
    let R₀ : ℝ := max 6 (10 * L / ε + 1)
    rw [eventually_atTop]
    refine ⟨R₀, fun R hR => ?_⟩
    have hR6 : 6 ≤ R := le_trans (le_max_left _ _) hR
    have hR5 : 5 < R := by linarith
    have hR_pos : 0 < R := by linarith
    have hR_big : 10 * L / ε < R := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hR)
    have h1 : L * ((R - 5) / R) ^ 2 ≤ ballDensity hexPacking R := ballDensity_hexPacking_lower hR5
    have h2 : 1 - 10 / R ≤ ((R - 5) / R) ^ 2 := by
      have hrew : (R - 5) / R = 1 - 5 / R := by field_simp [ne_of_gt hR_pos]
      rw [hrew]
      have hexp : (1 - 5 / R) ^ 2 = 1 - 10 / R + (5 / R) ^ 2 := by ring
      have hsq : 0 ≤ (5 / R) ^ 2 := sq_nonneg _
      linarith
    have h3 : L * (1 - 10 / R) ≤ L * ((R - 5) / R) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hL_pos)
    have h4 : 10 * L / R < ε := by
      rw [div_lt_iff₀ hR_pos]
      have := (div_lt_iff₀ hε).mp hR_big
      linarith
    have h5 : L - ε ≤ L * (1 - 10 / R) := by
      have heq : L * (1 - 10 / R) = L - 10 * L / R := by ring
      linarith
    linarith
  have hle : L - ε ≤ upperDensity hexPacking :=
    le_limsup_of_frequently_le hR_ev.frequently hbdd
  linarith

end HexagonalPacking

/--
A lower bound of $m_1\geq \pi/(8\sqrt{3})\approx 0.2267$ is given by taking the union of open
circular discs of radius $1/2$ at a regular hexagonal lattice suitably spaced apart
(see [ACMVZ23, Section 1]).
-/
theorem erdos_232.variants.hexagonal_lower_bound :
    Real.pi / (8 * Real.sqrt 3) ≤ m₁ := by
  have hbdd : BddAbove {d : ℝ | ∃ A : Set ℝ², NullMeasurableSet A volume ∧
      Erdos214.UnitDistanceAvoiding A ∧ upperDensity A = d} := by
    refine ⟨1, ?_⟩
    rintro d ⟨A, _, _, rfl⟩
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (ballDensity A) :=
      ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun R => (ballDensity_bounds A R).1)⟩
    exact limsup_le_of_le hbdd_ge.isCoboundedUnder_le
      (Filter.Eventually.of_forall fun R => (ballDensity_bounds A R).2)
  have hmem : upperDensity hexPacking ∈ {d : ℝ | ∃ A : Set ℝ², NullMeasurableSet A volume ∧
      Erdos214.UnitDistanceAvoiding A ∧ upperDensity A = d} :=
    ⟨hexPacking, hexPacking_nullMeasurable, hexPacking_unitDistanceAvoiding, rfl⟩
  exact le_trans lower_le_upperDensity_hexPacking (le_csSup hbdd hmem)

end Erdos232
