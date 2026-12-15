import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-!
# Peg Board Point #99 — Erdős Problem 174 (Every Ramsey Set is Spherical — EGMRSS 1973)

Unconditional Lean 4.36 proof of `Erdos174.erdos_174.variants.spherical` from
`FormalConjectures/ErdosProblems/174.lean`:

  `theorem erdos_174.variants.spherical {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))`
  `  (hA : IsRamsey A) : EuclideanGeometry.Cospherical A`

Promotion note: `Mathlib/Topology/MetricSpace/Congruence.olean` and
`Mathlib/Geometry/Euclidean/Sphere/Basic.olean` in the read-only `.lake` cache predate
`v4.36.0-rc1` (`incompatible header`), so `Congruent` (`Congruence.lean:42-43`) and
`EuclideanGeometry.Cospherical` (`Sphere/Basic.lean:149-150`) are inlined verbatim.

Proof (Erdős–Graham–Montgomery–Rothschild–Spencer–Straus 1973):
1. Suppose `A ⊆ ℝⁿ` is finite (`IsRamsey A`) and `¬ Cospherical A`. In particular `A` is nonempty.
2. In `H := EuclideanSpace ℝ A`, the vector `f(a) = ‖a‖^2` does not lie in the range `U` of
   `(c, t) ↦ (a ↦ 2 ⟪a, c⟫ + t)` (otherwise `‖a - c‖^2 = t + ‖c‖^2` makes `A` cospherical).
   Normalizing the orthogonal projection `v = Uᗮ.starProjection f ≠ 0` by `‖v‖^2` gives weights
   `w : A → ℝ` with `∑ w a = 0`, `∑ w a • a = 0`, and `∑ w a * ‖a‖^2 = 1`.
3. For any congruent copy `p : A → ℝᵈ`, expanding `‖p a - p b‖^2 = ‖a - b‖^2` against `w a * w b`
   gives `∑ w a • p a = 0`, and against `w a` at a basepoint `a₀` gives `∑ w a * ‖p a‖^2 = 1`.
4. Taking a finite `ℚ`-basis `b : Fin m → V` of `V = Submodule.span ℚ (Set.range w)` and clearing
   common positive denominator `D` yields integers `n_int : A → Fin m → ℤ` and reals `b' : Fin m → ℝ`
   with `w a = ∑ j, n_int a j * b' j` and `∑ a, n_int a j = 0` for every `j`.
5. Setting `N_tot = ∑ j, ∑ a, (n_int a j).natAbs` and `K = 4 * N_tot + 4`, color every `ℝᵈ` with
   `K^m` colors by `x ↦ (j ↦ ⌊K * Int.fract ((b' j / 2) * ‖x‖^2)⌋₊)`. Any monochromatic congruent
   copy `p` satisfies `|1/2 - Z| ≤ N_tot / K < 1/4` for an integer `Z : ℤ`, contradiction.
-/

/-- A congruence between indexed sets of vertices `v₁` and `v₂`.
Inlined verbatim from `Mathlib/Topology/MetricSpace/Congruence.lean:42-43`. -/
def Congruent {ι P₁ P₂ : Type*} [PseudoEMetricSpace P₁] [PseudoEMetricSpace P₂]
    (v₁ : ι → P₁) (v₂ : ι → P₂) : Prop :=
  ∀ i₁ i₂, edist (v₁ i₁) (v₁ i₂) = edist (v₂ i₁) (v₂ i₂)

namespace EuclideanGeometry

/-- A set of points is cospherical if they are equidistant from some point.
Inlined verbatim from `Mathlib/Geometry/Euclidean/Sphere/Basic.lean:149-150`. -/
def Cospherical {P : Type*} [MetricSpace P] (ps : Set P) : Prop :=
  ∃ (center : P) (radius : ℝ), ∀ p ∈ ps, dist p center = radius

end EuclideanGeometry

namespace Erdos174

/-- A finite set `A ⊆ ℝⁿ` is Ramsey if for every number `k ≥ 1` of colours there is a
dimension `d` such that every colouring of `ℝᵈ` with `k` colours has a monochromatic copy of
`A`. A copy of `A` is the image of a map `p : A → ℝᵈ` that preserves all distances. -/
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

section EGMRSSProof

private lemma exists_separating_weights {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    [Fintype A] [Nonempty A] (hnot : ¬ EuclideanGeometry.Cospherical A) :
    ∃ w : A → ℝ,
      (∑ a : A, w a = 0) ∧
      (∑ a : A, w a • (a : EuclideanSpace ℝ (Fin n)) = 0) ∧
      (∑ a : A, w a * ‖(a : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1) := by
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ A :=
    { toFun := fun p => WithLp.toLp 2 (fun a : A => 2 * inner ℝ (a : EuclideanSpace ℝ (Fin n)) p.1 + p.2)
      map_add' := fun p q => by
        ext a
        simp only [Prod.fst_add, Prod.snd_add, inner_add_right, PiLp.add_apply]
        ring
      map_smul' := fun r p => by
        ext a
        simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul,
          PiLp.smul_apply, RingHom.id_apply]
        ring }
  let U : Submodule ℝ (EuclideanSpace ℝ A) := LinearMap.range L
  let f : EuclideanSpace ℝ A := WithLp.toLp 2 (fun a : A => ‖(a : EuclideanSpace ℝ (Fin n))‖ ^ 2)
  have hf_not : f ∉ U := by
    rintro ⟨⟨c, t⟩, hct⟩
    apply hnot
    have ha_eq : ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        2 * inner ℝ (a : EuclideanSpace ℝ (Fin n)) c + t := by
      intro a
      have := congrArg (fun z : EuclideanSpace ℝ A => z a) hct
      exact this.symm
    have hdist_sq : ∀ a : A, dist (a : EuclideanSpace ℝ (Fin n)) c ^ 2 = t + ‖c‖ ^ 2 := by
      intro a
      rw [dist_eq_norm, norm_sub_sq_real, ha_eq a]
      ring
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hrad_nn : 0 ≤ t + ‖c‖ ^ 2 := by
      rw [← hdist_sq a₀]
      exact sq_nonneg _
    refine ⟨c, Real.sqrt (t + ‖c‖ ^ 2), fun x hx => ?_⟩
    have hsq : dist x c ^ 2 = Real.sqrt (t + ‖c‖ ^ 2) ^ 2 := by
      rw [Real.sq_sqrt hrad_nn]
      exact hdist_sq ⟨x, hx⟩
    nlinarith [dist_nonneg (x := x) (y := c), Real.sqrt_nonneg (t + ‖c‖ ^ 2)]
  have : FiniteDimensional ℝ U := inferInstance
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have : U.HasOrthogonalProjection := inferInstance
  let u : EuclideanSpace ℝ A := U.starProjection f
  let v : EuclideanSpace ℝ A := Uᗮ.starProjection f
  have hdecomp : u + v = f := Submodule.starProjection_add_starProjection_orthogonal f
  have hu_mem : u ∈ U := Submodule.starProjection_apply_mem U f
  have hv_mem : v ∈ Uᗮ := Submodule.starProjection_apply_mem Uᗮ f
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hf_not
    rw [← hdecomp, h0, add_zero]
    exact hu_mem
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hv_ne0 : ‖v‖ ^ 2 ≠ 0 := ne_of_gt hv_pos
  have hv_orth : ∀ z ∈ U, inner ℝ z v = 0 := fun z hz =>
    (Submodule.mem_orthogonal U v).mp hv_mem z hz
  have hinner_vf : inner ℝ f v = ‖v‖ ^ 2 := by
    rw [← hdecomp, inner_add_left, hv_orth u hu_mem, zero_add, real_inner_self_eq_norm_sq]
  let w : A → ℝ := fun a => v a / ‖v‖ ^ 2
  refine ⟨w, ?_, ?_, ?_⟩
  · have h01 : inner ℝ (L (0, 1)) v = 0 := hv_orth _ ⟨(0, 1), rfl⟩
    have hsum_v : ∑ a : A, v a = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h01
      simpa [dotProduct, L] using h01
    simp only [w, ← Finset.sum_div, hsum_v, zero_div]
  · ext i
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have hei : inner ℝ (L (ei, 0)) v = 0 := hv_orth _ ⟨(ei, 0), rfl⟩
    have hinner_ei : ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ x ei = x i := by
      intro x
      rw [EuclideanSpace.inner_single_right]
      simp
    have hsum_vi : ∑ a : A, v a * (a : EuclideanSpace ℝ (Fin n)) i = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hei
      have hterm : ∀ a : A,
          star (v a) * (L (ei, 0)) a = 2 * (v a * (a : EuclideanSpace ℝ (Fin n)) i) := by
        intro a
        change v a * (2 * inner ℝ (a : EuclideanSpace ℝ (Fin n)) ei + 0) = _
        rw [hinner_ei, add_zero]
        ring
      have h2 : 2 * ∑ a : A, v a * (a : EuclideanSpace ℝ (Fin n)) i = 0 := by
        rw [Finset.mul_sum]
        calc
          ∑ a : A, 2 * (v a * (a : EuclideanSpace ℝ (Fin n)) i)
              = ∑ a : A, star (v a) * (L (ei, 0)) a := Finset.sum_congr rfl fun a _ => (hterm a).symm
          _ = 0 := hei
      linarith
    have hcoord : (∑ a : A, w a • (a : EuclideanSpace ℝ (Fin n))) i =
        (∑ a : A, v a * (a : EuclideanSpace ℝ (Fin n)) i) / ‖v‖ ^ 2 := by
      have hsum_apply : (∑ a : A, w a • (a : EuclideanSpace ℝ (Fin n))) i =
          ∑ a : A, (w a • (a : EuclideanSpace ℝ (Fin n))) i := by
        simp [Finset.sum_apply]
      rw [hsum_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul, w]
      ring
    rw [hcoord, hsum_vi, zero_div]
    rfl
  · have hsum_vf : ∑ a : A, v a * ‖(a : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner_vf
      simpa [dotProduct, f] using hinner_vf
    have hrew : ∑ a : A, w a * ‖(a : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        (∑ a : A, v a * ‖(a : EuclideanSpace ℝ (Fin n))‖ ^ 2) / ‖v‖ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by simp only [w]; ring
    rw [hrew, hsum_vf, div_self hv_ne0]

private lemma congruent_weight_identities {n d : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    [Fintype A] [Nonempty A] {w : A → ℝ}
    (hw0 : ∑ a : A, w a = 0)
    (hw1 : ∑ a : A, w a • (a : EuclideanSpace ℝ (Fin n)) = 0)
    (hw2 : ∑ a : A, w a * ‖(a : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1)
    {p : A → EuclideanSpace ℝ (Fin d)}
    (hcong : Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p) :
    ∑ a : A, w a * ‖p a‖ ^ 2 = 1 := by
  have hdist_sq : ∀ a b : A,
      ‖p a - p b‖ ^ 2 = ‖(a : EuclideanSpace ℝ (Fin n)) - (b : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    intro a b
    have hed := hcong a b
    rw [edist_dist, edist_dist] at hed
    have hd : dist (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)) = dist (p a) (p b) :=
      (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp hed
    rw [← dist_eq_norm, ← dist_eq_norm, hd]
  have hexpand_sum : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : A → E),
      ∑ a : A, ∑ b : A, (w a * w b) * ‖q a - q b‖ ^ 2 = -2 * ‖∑ a : A, w a • q a‖ ^ 2 := by
    intro E _ _ q
    have hterm : ∀ a b : A,
        (w a * w b) * ‖q a - q b‖ ^ 2 =
          (w a * ‖q a‖ ^ 2) * w b - 2 * inner ℝ (w a • q a) (w b • q b) +
            w a * (w b * ‖q b‖ ^ 2) := by
      intro a b
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw0]
    simp only [mul_zero, zero_mul, zero_sub, add_zero]
    have hbilin :
        ∑ a : A, ∑ b : A, inner ℝ (w a • q a) (w b • q b) =
          ‖∑ a : A, w a • q a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
    rw [hbilin]
    ring
  have hp1 : ∑ a : A, w a • p a = 0 := by
    have hEq :
        ∑ a : A, ∑ b : A, (w a * w b) * ‖p a - p b‖ ^ 2 =
          ∑ a : A, ∑ b : A,
            (w a * w b) * ‖(a : EuclideanSpace ℝ (Fin n)) - (b : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hdist_sq a b]
    rw [hexpand_sum p, hexpand_sum (fun a : A => (a : EuclideanSpace ℝ (Fin n))), hw1, norm_zero] at hEq
    have hnorm0 : ‖∑ a : A, w a • p a‖ = 0 := by nlinarith [norm_nonneg (∑ a : A, w a • p a)]
    exact norm_eq_zero.mp hnorm0
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hsingle : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : A → E),
      ∑ a : A, w a • q a = 0 →
        ∑ a : A, w a * ‖q a - q a₀‖ ^ 2 = ∑ a : A, w a * ‖q a‖ ^ 2 := by
    intro E _ _ q hq1
    have hterm : ∀ a : A,
        w a * ‖q a - q a₀‖ ^ 2 =
          w a * ‖q a‖ ^ 2 - 2 * inner ℝ (w a • q a) (q a₀) + w a * ‖q a₀‖ ^ 2 := by
      intro a
      rw [norm_sub_sq_real, real_inner_smul_left]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw0, zero_mul, add_zero]
    have hlin : ∑ a : A, inner ℝ (w a • q a) (q a₀) = 0 := by
      rw [← sum_inner, hq1, inner_zero_left]
    rw [hlin]
    ring
  have hEq0 :
      ∑ a : A, w a * ‖p a - p a₀‖ ^ 2 =
        ∑ a : A, w a * ‖(a : EuclideanSpace ℝ (Fin n)) - (a₀ : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [hdist_sq a a₀]
  rw [hsingle p hp1, hsingle (fun a : A => (a : EuclideanSpace ℝ (Fin n))) hw1, hw2] at hEq0
  exact hEq0

private lemma exists_integer_basis_decomp {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∑ a : ι, w a = 0) :
    ∃ (m : ℕ) (n_int : ι → Fin m → ℤ) (b' : Fin m → ℝ),
      (∀ a : ι, w a = ∑ j : Fin m, (n_int a j : ℝ) * b' j) ∧
      (∀ j : Fin m, ∑ a : ι, n_int a j = 0) := by
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range w)
  have hfin : (Set.range w).Finite := Set.finite_range w
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ hfin
  let m : ℕ := Module.finrank ℚ V
  let b : Module.Basis (Fin m) ℚ V := Module.finBasis ℚ V
  let wV : ι → V := fun a => ⟨w a, Submodule.subset_span ⟨a, rfl⟩⟩
  let q : ι → Fin m → ℚ := fun a j => b.repr (wV a) j
  have hq_sum : ∀ j : Fin m, ∑ a : ι, q a j = 0 := by
    intro j
    have hwV_sum : ∑ a : ι, wV a = 0 := by
      ext
      simp only [Submodule.coe_sum, ZeroMemClass.coe_zero, wV]
      exact hw0
    have hcoord : ∑ a : ι, q a j = b.coord j (∑ a : ι, wV a) := by
      rw [map_sum]
      rfl
    rw [hcoord, hwV_sum, map_zero]
  have hw_repr : ∀ a : ι, w a = ∑ j : Fin m, (q a j : ℝ) * ((b j : V) : ℝ) := by
    intro a
    have hsum := b.sum_repr (wV a)
    have hval := congrArg (fun v : V => (v : ℝ)) hsum
    simp only [Submodule.coe_sum, SetLike.val_smul, wV, Rat.smul_def] at hval
    exact hval.symm
  let D : ℕ := ∏ a : ι, ∏ j : Fin m, (q a j).den
  have hD_pos : 0 < D := Finset.prod_pos fun a _ => Finset.prod_pos fun j _ => (q a j).pos
  have hD_neR : (D : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD_pos
  have hdvd : ∀ a : ι, ∀ j : Fin m, (q a j).den ∣ D := by
    intro a j
    have h1 : (q a j).den ∣ ∏ j' : Fin m, (q a j').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 : (∏ j' : Fin m, (q a j').den) ∣ D :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    exact dvd_trans h1 h2
  let n_int : ι → Fin m → ℤ := fun a j => (q a j).num * ((D / (q a j).den : ℕ) : ℤ)
  have hn_castQ : ∀ a : ι, ∀ j : Fin m, (n_int a j : ℚ) = (D : ℚ) * q a j := by
    intro a j
    have hden_ne : ((q a j).den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (q a j).pos
    have hdiv : ((D / (q a j).den : ℕ) : ℚ) = (D : ℚ) / ((q a j).den : ℚ) :=
      Nat.cast_div (hdvd a j) hden_ne
    calc
      (n_int a j : ℚ) = ((q a j).num : ℚ) * ((D : ℚ) / ((q a j).den : ℚ)) := by
        simp only [n_int, Int.cast_mul, Int.cast_natCast, hdiv]
      _ = (D : ℚ) * (((q a j).num : ℚ) / ((q a j).den : ℚ)) := by ring
      _ = (D : ℚ) * q a j := by rw [Rat.num_div_den]
  have hn_castR : ∀ a : ι, ∀ j : Fin m, (n_int a j : ℝ) = (D : ℝ) * (q a j : ℝ) := by
    intro a j
    have h := congrArg (fun r : ℚ => (r : ℝ)) (hn_castQ a j)
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using h
  let b' : Fin m → ℝ := fun j => ((b j : V) : ℝ) / (D : ℝ)
  refine ⟨m, n_int, b', ?_, ?_⟩
  · intro a
    rw [hw_repr a]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn_castR a j]
    simp only [b']
    field_simp [hD_neR]
  · intro j
    have hQ : ((∑ a : ι, n_int a j : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [hn_castQ]
      rw [← Finset.mul_sum, hq_sum j, mul_zero]
    exact Int.cast_injective (α := ℚ) (by simpa using hQ)

end EGMRSSProof

/--
Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus [EGMRSS73] proved that every Ramsey
set is 'spherical': it lies on the surface of some sphere.
-/
theorem erdos_174.variants.spherical {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : IsRamsey A) : EuclideanGeometry.Cospherical A := by
  by_contra hnot
  rcases hA with ⟨hfin, hram⟩
  have : Fintype A := hfin.fintype
  have : Nonempty A := by
    by_contra hempty
    apply hnot
    refine ⟨0, 0, fun x hx => False.elim (hempty ⟨⟨x, hx⟩⟩)⟩
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_separating_weights hnot
  obtain ⟨m, n_int, b', hw_eq, hn_sum0⟩ := exists_integer_basis_decomp w hw0
  let N_tot : ℕ := ∑ j : Fin m, ∑ a : A, (n_int a j).natAbs
  let K : ℕ := 4 * N_tot + 4
  have hK_pos : 0 < K := by dsimp [K]; exact Nat.succ_pos _
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_ge1 : 1 ≤ K := hK_pos
  let k : ℕ := K ^ m
  have hk_ge1 : 1 ≤ k := Nat.one_le_pow m K hK_ge1
  obtain ⟨d, hd⟩ := hram k hk_ge1
  have hcard : Fintype.card (Fin m → Fin K) = k := by
    simp only [Fintype.card_fun, Fintype.card_fin, k]
  let e : (Fin m → Fin K) ≃ Fin k := Fintype.equivFinOfCardEq hcard
  let colorVec : EuclideanSpace ℝ (Fin d) → (Fin m → Fin K) := fun x j =>
    ⟨Nat.floor ((K : ℝ) * Int.fract ((b' j / 2) * ‖x‖ ^ 2)), by
      rw [Nat.floor_lt (mul_nonneg (le_of_lt hK_posR) (Int.fract_nonneg _))]
      have hlt : Int.fract ((b' j / 2) * ‖x‖ ^ 2) < 1 := Int.fract_lt_one _
      nlinarith⟩
  obtain ⟨p, hcong, col, hcol⟩ := hd (fun x => e (colorVec x))
  have hp2 : ∑ a : A, w a * ‖p a‖ ^ 2 = 1 :=
    congruent_weight_identities hw0 hw1 hw2 hcong
  let r_col : Fin m → Fin K := e.symm col
  have hcolor_eq : ∀ a : A, ∀ j : Fin m,
      Nat.floor ((K : ℝ) * Int.fract ((b' j / 2) * ‖p a‖ ^ 2)) = (r_col j).val := by
    intro a j
    have h1 : colorVec (p a) = r_col := by
      have := hcol a
      simpa [r_col] using congrArg e.symm this
    exact congrArg (fun f : Fin m → Fin K => (f j).val) h1
  let y : A → Fin m → ℝ := fun a j => (b' j / 2) * ‖p a‖ ^ 2
  let eps : A → Fin m → ℝ := fun a j =>
    Int.fract (y a j) - ((r_col j).val : ℝ) / (K : ℝ)
  have heps_abs : ∀ a : A, ∀ j : Fin m, |eps a j| ≤ 1 / (K : ℝ) := by
    intro a j
    have hnn : 0 ≤ (K : ℝ) * Int.fract (y a j) :=
      mul_nonneg (le_of_lt hK_posR) (Int.fract_nonneg _)
    have hlo : ((r_col j).val : ℝ) ≤ (K : ℝ) * Int.fract (y a j) := by
      rw [← hcolor_eq a j]
      exact Nat.floor_le hnn
    have hhi : (K : ℝ) * Int.fract (y a j) < ((r_col j).val : ℝ) + 1 := by
      rw [← hcolor_eq a j]
      exact Nat.lt_floor_add_one _
    have hlo' : 0 ≤ eps a j := by
      unfold eps
      rw [sub_nonneg, div_le_iff₀ hK_posR, mul_comm]
      exact hlo
    have hhi' : eps a j ≤ 1 / (K : ℝ) := by
      unfold eps
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hK_posR, mul_comm]
      linarith
    rw [abs_of_nonneg hlo']
    exact hhi'
  have hy_decomp : ∀ a : A, ∀ j : Fin m,
      y a j = (Int.floor (y a j) : ℝ) + ((r_col j).val : ℝ) / (K : ℝ) + eps a j := by
    intro a j
    unfold eps Int.fract
    ring
  let Z : ℤ := ∑ j : Fin m, ∑ a : A, n_int a j * Int.floor (y a j)
  let E : ℝ := ∑ j : Fin m, ∑ a : A, (n_int a j : ℝ) * eps a j
  have hmain_eq : (1 / 2 : ℝ) = (Z : ℝ) + E := by
    have hlhs : ∑ j : Fin m, ∑ a : A, (n_int a j : ℝ) * y a j = 1 / 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ a : A, ∑ j : Fin m, (n_int a j : ℝ) * y a j = (1 / 2 : ℝ) * (w a * ‖p a‖ ^ 2) := by
        intro a
        rw [hw_eq a, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [y]; ring
      simp_rw [hinner, ← Finset.mul_sum, hp2, mul_one]
    have hrhs : ∑ j : Fin m, ∑ a : A, (n_int a j : ℝ) * y a j = (Z : ℝ) + E := by
      have hterm : ∀ j : Fin m, ∀ a : A,
          (n_int a j : ℝ) * y a j =
            (n_int a j : ℝ) * (Int.floor (y a j) : ℝ) +
              (n_int a j : ℝ) * (((r_col j).val : ℝ) / (K : ℝ)) +
              (n_int a j : ℝ) * eps a j := by
        intro j a
        conv_lhs => rw [hy_decomp a j]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hmid : ∑ j : Fin m, ∑ a : A, (n_int a j : ℝ) * (((r_col j).val : ℝ) / (K : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul]
        have h0 : ∑ a : A, (n_int a j : ℝ) = 0 := by
          have := congrArg (fun z : ℤ => (z : ℝ)) (hn_sum0 j)
          simpa using this
        rw [h0, zero_mul]
      rw [hmid, add_zero]
      simp only [Z, E, Int.cast_sum, Int.cast_mul]
    exact hlhs.symm.trans hrhs
  have hE_lt : |E| < 1 / 4 := by
    have hE_le : |E| ≤ (N_tot : ℝ) / (K : ℝ) := by
      calc
        |E| ≤ ∑ j : Fin m, |∑ a : A, (n_int a j : ℝ) * eps a j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, ∑ a : A, |(n_int a j : ℝ) * eps a j| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, ∑ a : A, ((n_int a j).natAbs : ℝ) * (1 / (K : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          have hna : |(n_int a j : ℝ)| = ((n_int a j).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [hna]
          exact mul_le_mul_of_nonneg_left (heps_abs a j) (Nat.cast_nonneg _)
        _ = (N_tot : ℝ) / (K : ℝ) := by
          simp_rw [← Finset.sum_mul]
          rw [← div_eq_mul_one_div]
          simp only [N_tot, Nat.cast_sum]
    have hlt : (N_tot : ℝ) / (K : ℝ) < 1 / 4 := by
      rw [div_lt_div_iff₀ hK_posR (by norm_num)]
      have hKR : (K : ℝ) = 4 * (N_tot : ℝ) + 4 := by push_cast [K]; ring
      linarith
    exact lt_of_le_of_lt hE_le hlt
  have hZ_bounds : (1 / 4 : ℝ) < (Z : ℝ) ∧ (Z : ℝ) < (3 / 4 : ℝ) := by
    have habs := abs_lt.mp hE_lt
    constructor <;> linarith
  rcases le_or_gt Z 0 with hZ0 | hZpos
  · have hZ0R : (Z : ℝ) ≤ 0 := by exact_mod_cast hZ0
    linarith
  · have hZ1 : 1 ≤ Z := Int.add_one_le_iff.mpr hZpos
    have hZ1R : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ1
    linarith

end Erdos174
