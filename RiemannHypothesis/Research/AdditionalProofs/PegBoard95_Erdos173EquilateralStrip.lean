import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-!
# Peg Board Point #98 — Erdős Problem 173 (Equilateral Strip Coloring Exception)

Unconditional Lean 4.36 proof of `Erdos173.erdos_173.variants.equilateral_exception` from
`FormalConjectures/ErdosProblems/173.lean`:

  `theorem erdos_173.variants.equilateral_exception : ∃ (c : ℝ² → Fin 2) (T : Triangle ℝ ℝ²),`
  `  dist (T.points 0) (T.points 1) = dist (T.points 1) (T.points 2) ∧`
  `  dist (T.points 1) (T.points 2) = dist (T.points 2) (T.points 0) ∧`
  `  ¬ HasMonochromaticCopy c T`

Promotion note: `Mathlib/Topology/MetricSpace/Congruence.olean` in the read-only `.lake` cache
predates `v4.36.0-rc1` (`incompatible header`), so `Congruent` and `≅` are inlined verbatim from
`Mathlib/Topology/MetricSpace/Congruence.lean:42-46`.

Proof:
1. Color `ℝ²` into alternating horizontal unit-height strips `c p := if ⌊p 1⌋ % 2 = 0 then 0 else 1`.
2. Take the equilateral triangle `T` of side length `s = 2 / √3` (`s^2 = 4 / 3`) with vertices
   `(0, 0)`, `(s, 0)`, `(s / 2, 1)`.
3. For any three points `A, B, C ∈ ℝ²` with pairwise squared distances `4 / 3`, eliminating the
   `x`-coordinates gives `(B 1 - A 1)^2 + (C 1 - A 1)^2 - (B 1 - A 1) * (C 1 - A 1) = 1`.
4. Sorting `A, B, C` so `A 1 ≤ B 1 ≤ C 1` and setting `a = B 1 - A 1 ≥ 0`, `b = C 1 - B 1 ≥ 0`
   yields `a^2 + a * b + b^2 = 1`.
5. If all three lie in the same color class (`⌊A 1⌋ % 2 = ⌊B 1⌋ % 2 = ⌊C 1⌋ % 2`), then either
   `⌊A 1⌋ = ⌊C 1⌋` (forcing `a + b < 1`, so `a^2 + a*b + b^2 < 1`), or `⌊A 1⌋ + 2 ≤ ⌊C 1⌋`
   (forcing `b > 1` if `⌊B 1⌋ = ⌊A 1⌋`, or `a > 1` if `⌊A 1⌋ + 2 ≤ ⌊B 1⌋`, so `a^2 + a*b + b^2 > 1`),
   contradiction.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A congruence between indexed sets of vertices `v₁` and `v₂`.
Inlined verbatim from `Mathlib/Topology/MetricSpace/Congruence.lean:42-46`. -/
def Congruent {ι P₁ P₂ : Type*} [PseudoEMetricSpace P₁] [PseudoEMetricSpace P₂]
    (v₁ : ι → P₁) (v₂ : ι → P₂) : Prop :=
  ∀ i₁ i₂, edist (v₁ i₁) (v₁ i₂) = edist (v₂ i₁) (v₂ i₂)

@[inherit_doc]
scoped[Congruent] infixl:25 " ≅ " => Congruent

open Affine
open scoped Congruent EuclideanGeometry

namespace Erdos173

/--
The colouring `c` contains a monochromatic triangle congruent to `T`.

Since `T'` is arbitrary, relabellings and reflections of `T` are allowed. Rescaling is not.
-/
def HasMonochromaticCopy (c : ℝ² → Fin 2) (T : Triangle ℝ ℝ²) : Prop :=
  ∃ T' : Triangle ℝ ℝ², (T'.points ≅ T.points) ∧ ∃ i, ∀ j, c (T'.points j) = i

section StripConstruction

private noncomputable def stripColor (p : ℝ²) : Fin 2 :=
  if Int.floor (p 1) % 2 = 0 then 0 else 1

private lemma stripColor_eq_iff (p q : ℝ²) :
    stripColor p = stripColor q ↔ Int.floor (p 1) % 2 = Int.floor (q 1) % 2 := by
  unfold stripColor
  rcases Int.emod_two_eq_zero_or_one (Int.floor (p 1)) with hp | hp <;>
  rcases Int.emod_two_eq_zero_or_one (Int.floor (q 1)) with hq | hq <;>
  simp [hp, hq]

private lemma add_two_le_of_lt_of_emod_two_eq {x y : ℤ} (hxy : x < y) (hmod : x % 2 = y % 2) :
    x + 2 ≤ y := by
  have hle : x + 1 ≤ y := Int.add_one_le_iff.mpr hxy
  rcases eq_or_lt_of_le hle with hEq | hlt
  · exfalso
    rw [← hEq] at hmod
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have : (x + 1) % 2 = 1 := by rw [Int.add_emod, hx]; norm_num
      linarith
    · have : (x + 1) % 2 = 0 := by rw [Int.add_emod, hx]; norm_num
      linarith
  · linarith [Int.add_one_le_iff.mpr hlt]

private noncomputable def sSide : ℝ := 2 / Real.sqrt 3

private lemma sSide_pos : 0 < sSide :=
  div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

private lemma sSide_sq : sSide ^ 2 = 4 / 3 := by
  unfold sSide
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private noncomputable def mkPt (x y : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x, y]

private lemma dist_sq_eq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private noncomputable def eqPts : Fin 3 → ℝ² :=
  ![mkPt 0 0, mkPt sSide 0, mkPt (sSide / 2) 1]

private lemma eqPts_affineIndependent : AffineIndependent ℝ eqPts := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ eqPts 0]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : (∑ j : {x : Fin 3 // x ≠ 0}, g j • (eqPts j.1 -ᵥ eqPts 0)) 0 = 0 := by
    rw [hg]; rfl
  have h1 : (∑ j : {x : Fin 3 // x ≠ 0}, g j • (eqPts j.1 -ᵥ eqPts 0)) 1 = 0 := by
    rw [hg]; rfl
  let j1 : {x : Fin 3 // x ≠ 0} := ⟨1, by intro h; cases congrArg Fin.val h⟩
  let j2 : {x : Fin 3 // x ≠ 0} := ⟨2, by intro h; cases congrArg Fin.val h⟩
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {j1, j2} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    fin_cases x
    · exact False.elim (hx rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hjne : j1 ≠ j2 := by intro h; cases congrArg (fun z => z.1.val) h
  rw [huniv, Finset.sum_pair hjne] at h0 h1
  have hv10 : (eqPts 1 -ᵥ eqPts 0) 0 = sSide := by simp [eqPts, mkPt]
  have hv11 : (eqPts 1 -ᵥ eqPts 0) 1 = 0 := by simp [eqPts, mkPt]
  have hv20 : (eqPts 2 -ᵥ eqPts 0) 0 = sSide / 2 := by simp [eqPts, mkPt]
  have hv21 : (eqPts 2 -ᵥ eqPts 0) 1 = 1 := by simp [eqPts, mkPt]
  have hg2 : g j2 = 0 := by
    change g j1 * (eqPts 1 -ᵥ eqPts 0) 1 + g j2 * (eqPts 2 -ᵥ eqPts 0) 1 = 0 at h1
    rw [hv11, hv21] at h1
    linarith
  have hg1 : g j1 = 0 := by
    change g j1 * (eqPts 1 -ᵥ eqPts 0) 0 + g j2 * (eqPts 2 -ᵥ eqPts 0) 0 = 0 at h0
    rw [hv10, hv20, hg2] at h0
    have hmul : g j1 * sSide = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt sSide_pos)
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact False.elim (hx rfl)
  · exact hg1
  · exact hg2

private noncomputable def eqTriangle : Triangle ℝ ℝ² :=
  ⟨eqPts, eqPts_affineIndependent⟩

private lemma eqTriangle_dist_01 : dist (eqTriangle.points 0) (eqTriangle.points 1) = sSide := by
  have hsq : dist (eqTriangle.points 0) (eqTriangle.points 1) ^ 2 = sSide ^ 2 := by
    rw [dist_sq_eq_coords]
    simp only [eqTriangle, eqPts, mkPt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, WithLp.ofLp_toLp]
    ring
  nlinarith [dist_nonneg (x := eqTriangle.points 0) (y := eqTriangle.points 1), sSide_pos]

private lemma eqTriangle_dist_12 : dist (eqTriangle.points 1) (eqTriangle.points 2) = sSide := by
  have hsq : dist (eqTriangle.points 1) (eqTriangle.points 2) ^ 2 = sSide ^ 2 := by
    change dist (mkPt sSide 0) (mkPt (sSide / 2) 1) ^ 2 = sSide ^ 2
    rw [dist_sq_eq_coords]
    simp only [mkPt, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hs := sSide_sq
    nlinarith
  nlinarith [dist_nonneg (x := eqTriangle.points 1) (y := eqTriangle.points 2), sSide_pos]

private lemma eqTriangle_dist_20 : dist (eqTriangle.points 2) (eqTriangle.points 0) = sSide := by
  have hsq : dist (eqTriangle.points 2) (eqTriangle.points 0) ^ 2 = sSide ^ 2 := by
    change dist (mkPt (sSide / 2) 1) (mkPt 0 0) ^ 2 = sSide ^ 2
    rw [dist_sq_eq_coords]
    simp only [mkPt, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hs := sSide_sq
    nlinarith
  nlinarith [dist_nonneg (x := eqTriangle.points 2) (y := eqTriangle.points 0), sSide_pos]

private lemma equilateral_y_identity {A B C : ℝ²}
    (hAB : dist A B ^ 2 = 4 / 3) (hBC : dist B C ^ 2 = 4 / 3) (hCA : dist C A ^ 2 = 4 / 3) :
    (B 1 - A 1) ^ 2 + (C 1 - A 1) ^ 2 - (B 1 - A 1) * (C 1 - A 1) = 1 := by
  rw [dist_sq_eq_coords] at hAB hBC hCA
  set ux := B 0 - A 0
  set uy := B 1 - A 1
  set vx := C 0 - A 0
  set vy := C 1 - A 1
  have e1 : ux ^ 2 + uy ^ 2 = 4 / 3 := by linarith
  have e2 : vx ^ 2 + vy ^ 2 = 4 / 3 := by linarith
  have e3 : (ux - vx) ^ 2 + (uy - vy) ^ 2 = 4 / 3 := by
    have h0 : B 0 - C 0 = ux - vx := by ring
    have h1 : B 1 - C 1 = uy - vy := by ring
    rw [h0, h1] at hBC
    exact hBC
  have hdot : ux * vx = 2 / 3 - uy * vy := by linarith
  have hsq : (ux * vx) ^ 2 = (2 / 3 - uy * vy) ^ 2 := congrArg (· ^ 2) hdot
  have hprod : (ux * vx) ^ 2 = (4 / 3 - uy ^ 2) * (4 / 3 - vy ^ 2) := by
    calc
      (ux * vx) ^ 2 = ux ^ 2 * vx ^ 2 := by ring
      _ = (4 / 3 - uy ^ 2) * (4 / 3 - vy ^ 2) := by rw [show ux ^ 2 = 4 / 3 - uy ^ 2 by linarith,
          show vx ^ 2 = 4 / 3 - vy ^ 2 by linarith]
  nlinarith

private lemma no_mono_ordered_equilateral {A B C : ℝ²}
    (hyAB : A 1 ≤ B 1) (hyBC : B 1 ≤ C 1)
    (hAB : dist A B ^ 2 = 4 / 3) (hBC : dist B C ^ 2 = 4 / 3) (hCA : dist C A ^ 2 = 4 / 3)
    (hcAB : stripColor A = stripColor B) (hcAC : stripColor A = stripColor C) :
    False := by
  have hid := equilateral_y_identity hAB hBC hCA
  set a := B 1 - A 1
  set b := C 1 - B 1
  have ha : 0 ≤ a := sub_nonneg.mpr hyAB
  have hb : 0 ≤ b := sub_nonneg.mpr hyBC
  have hab_id : a ^ 2 + a * b + b ^ 2 = 1 := by
    have hCAy : C 1 - A 1 = a + b := by ring
    rw [hCAy] at hid
    nlinarith
  have hmAB : Int.floor (A 1) % 2 = Int.floor (B 1) % 2 := (stripColor_eq_iff A B).mp hcAB
  have hmAC : Int.floor (A 1) % 2 = Int.floor (C 1) % 2 := (stripColor_eq_iff A C).mp hcAC
  have hflAB : Int.floor (A 1) ≤ Int.floor (B 1) := Int.floor_mono hyAB
  have hflAC : Int.floor (A 1) ≤ Int.floor (C 1) := Int.floor_mono (le_trans hyAB hyBC)
  rcases eq_or_lt_of_le hflAC with hEq | hLt
  · have hA_ge : (Int.floor (A 1) : ℝ) ≤ A 1 := Int.floor_le (A 1)
    have hC_lt : C 1 < (Int.floor (C 1) : ℝ) + 1 := Int.lt_floor_add_one (C 1)
    rw [← hEq] at hC_lt
    have hab_lt : a + b < 1 := by linarith
    nlinarith
  · have hC_ge2 : Int.floor (A 1) + 2 ≤ Int.floor (C 1) :=
      add_two_le_of_lt_of_emod_two_eq hLt hmAC
    rcases eq_or_lt_of_le hflAB with hBA | hBLt
    · have hB_lt : B 1 < (Int.floor (A 1) : ℝ) + 1 := by
        rw [hBA]
        exact Int.lt_floor_add_one (B 1)
      have hC_ge : (Int.floor (A 1) : ℝ) + 2 ≤ C 1 := by
        have h1 : ((Int.floor (A 1) + 2 : ℤ) : ℝ) ≤ (Int.floor (C 1) : ℝ) := by
          exact_mod_cast hC_ge2
        have h2 : (Int.floor (C 1) : ℝ) ≤ C 1 := Int.floor_le (C 1)
        push_cast at h1
        linarith
      have hb_gt : 1 < b := by linarith
      nlinarith
    · have hB_ge2 : Int.floor (A 1) + 2 ≤ Int.floor (B 1) :=
        add_two_le_of_lt_of_emod_two_eq hBLt hmAB
      have hA_lt : A 1 < (Int.floor (A 1) : ℝ) + 1 := Int.lt_floor_add_one (A 1)
      have hB_ge : (Int.floor (A 1) : ℝ) + 2 ≤ B 1 := by
        have h1 : ((Int.floor (A 1) + 2 : ℤ) : ℝ) ≤ (Int.floor (B 1) : ℝ) := by
          exact_mod_cast hB_ge2
        have h2 : (Int.floor (B 1) : ℝ) ≤ B 1 := Int.floor_le (B 1)
        push_cast at h1
        linarith
      have ha_gt : 1 < a := by linarith
      nlinarith

private lemma no_mono_equilateral {P Q R : ℝ²}
    (hPQ : dist P Q ^ 2 = 4 / 3) (hQR : dist Q R ^ 2 = 4 / 3) (hRP : dist R P ^ 2 = 4 / 3)
    (hcPQ : stripColor P = stripColor Q) (hcPR : stripColor P = stripColor R) :
    False := by
  have hQP : dist Q P ^ 2 = 4 / 3 := by rwa [dist_comm]
  have hRQ : dist R Q ^ 2 = 4 / 3 := by rwa [dist_comm]
  have hPR : dist P R ^ 2 = 4 / 3 := by rwa [dist_comm]
  have hcQR : stripColor Q = stripColor R := hcPQ.symm.trans hcPR
  rcases le_total (P 1) (Q 1) with h1 | h1
  · rcases le_total (Q 1) (R 1) with h2 | h2
    · exact no_mono_ordered_equilateral h1 h2 hPQ hQR hRP hcPQ hcPR
    · rcases le_total (P 1) (R 1) with h3 | h3
      · exact no_mono_ordered_equilateral h3 h2 hPR hRQ hQP hcPR hcPQ
      · exact no_mono_ordered_equilateral h3 h1 hRP hPQ hQR hcPR.symm hcQR.symm
  · rcases le_total (P 1) (R 1) with h2 | h2
    · exact no_mono_ordered_equilateral h1 h2 hQP hPR hRQ hcPQ.symm hcQR
    · rcases le_total (Q 1) (R 1) with h3 | h3
      · exact no_mono_ordered_equilateral h3 h2 hQR hRP hPQ hcQR hcPQ.symm
      · exact no_mono_ordered_equilateral h3 h1 hRQ hQP hPR hcQR.symm hcPR.symm

end StripConstruction

/--
The exceptional triangle can exist: colouring the plane in alternating half-open strips of
suitable width gives no monochromatic copy of some equilateral triangle.
-/
theorem erdos_173.variants.equilateral_exception : ∃ (c : ℝ² → Fin 2) (T : Triangle ℝ ℝ²),
    dist (T.points 0) (T.points 1) = dist (T.points 1) (T.points 2) ∧
    dist (T.points 1) (T.points 2) = dist (T.points 2) (T.points 0) ∧
    ¬ HasMonochromaticCopy c T := by
  refine ⟨stripColor, eqTriangle, ?_, ?_, ?_⟩
  · rw [eqTriangle_dist_01, eqTriangle_dist_12]
  · rw [eqTriangle_dist_12, eqTriangle_dist_20]
  · rintro ⟨T', hcong, col, hcol⟩
    have hdist : ∀ i j : Fin 3, dist (T'.points i) (T'.points j) =
        dist (eqTriangle.points i) (eqTriangle.points j) := by
      intro i j
      have hed := hcong i j
      rw [edist_dist, edist_dist] at hed
      exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp hed
    have h01 : dist (T'.points 0) (T'.points 1) ^ 2 = 4 / 3 := by
      rw [hdist 0 1, eqTriangle_dist_01, sSide_sq]
    have h12 : dist (T'.points 1) (T'.points 2) ^ 2 = 4 / 3 := by
      rw [hdist 1 2, eqTriangle_dist_12, sSide_sq]
    have h20 : dist (T'.points 2) (T'.points 0) ^ 2 = 4 / 3 := by
      rw [hdist 2 0, eqTriangle_dist_20, sSide_sq]
    exact no_mono_equilateral h01 h12 h20
      ((hcol 0).trans (hcol 1).symm) ((hcol 0).trans (hcol 2).symm)

end Erdos173
