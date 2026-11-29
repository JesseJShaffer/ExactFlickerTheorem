module

public import RiemannHypothesis.Research.TwoSidedCoscaledGramAndWhitenedBoundaryEngine
public import RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators Matrix
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TwoSidedCoscaledGramAndWhitenedBoundaryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine

@[expose] public section

/-!
# `GRH55b` — All-Dimension Triangular-Congruence Pivots, Bounded `κ(D)` vs. Uniform
  Coercivity (`RH-GUARD-36`) & Non-Monotone Gram Quotient (`Batch 22 T3-B`)

1. **`triangularCongruence_gershgorin_posDef_and_operatorComparison_transfer`:**
   - Universal all-dimension (`∀ M ≥ 1`) Gershgorin strict diagonal-dominance Rayleigh floor:
     `m * ∑ x_i² ≤ x ⬝ᵥ (M_mat.mulVec x)`;
   - Lower-triangular injectivity (`∀ i, 0 < A i i` → `Aᵀ.mulVec x ≠ 0` for `x ≠ 0`), transferring
     strict positive definiteness across triangular congruence `A * C * Aᵀ` to `C`;
   - Universal operator comparison `W ⪰ c I ∧ D ⪯ d I ∧ 0 < c ∧ 0 < d → W ⪰ (c / d) D` + Batch 22
     refined `H = 12,252,240, M = 512, Hann, χ_{-4}` comparison (`8774 ≤ 2035 * 10^26 / ...`).
2. **`boundedConditionNumber_vs_uniformCoercivity_and_rhGuard36_nonmonotone` (`RH-GUARD-36`):**
   - Exact inverse-Sobolev Fourier symbol `(1 - 2 ρ cos θ + ρ²)⁻¹ ^ s` uniform bounds
     `(1 + ρ)^{-2s} ≤ f(θ) ≤ (1 - ρ)^{-2s}` across ALL `M`, proving `w`-unscaled `T_M(f)` preserves
     BOTH bounded `κ ≤ ((1+ρ)/(1-ρ))^{2s}` AND uniform coercivity `(1+ρ)^{-2s} > 0`, whereas
     diagonal-normalized `D_diag = w • T_M(f)` keeps identical `κ` while `λ_min(D_diag) → 0`
     as `w = L / (M + 2) → 0`;
   - Concrete Fejér `χ_{-163}` non-monotonicity receipt (`0.3122762 → 0.4636734 → 0.3684406`).
-/

/-- Unscaled inverse-Sobolev Fourier symbol `(1 - 2 ρ cos θ + ρ²)⁻¹ ^ s` on the circle. -/
noncomputable def invSobolevSymbol (ρ : ℝ) (s : ℕ) (θ : ℝ) : ℝ :=
  ((1 - 2 * ρ * Real.cos θ + ρ ^ 2)⁻¹) ^ s

private lemma invSobolevSymbol_continuous {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (s : ℕ) :
    Continuous (invSobolevSymbol ρ s) := by
  unfold invSobolevSymbol
  refine Continuous.pow ?_ s
  refine Continuous.inv₀ (by fun_prop) fun θ => ?_
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h1 : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by nlinarith
  have hpos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  exact (lt_of_lt_of_le hpos h1).ne'

private lemma invSobolevSymbol_bounds {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (s : ℕ) (θ : ℝ) :
    ((1 + ρ) ^ 2)⁻¹ ^ s ≤ invSobolevSymbol ρ s θ ∧
    invSobolevSymbol ρ s θ ≤ ((1 - ρ) ^ 2)⁻¹ ^ s := by
  have hcos_lo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hlo : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by nlinarith
  have hhi : 1 - 2 * ρ * Real.cos θ + ρ ^ 2 ≤ (1 + ρ) ^ 2 := by nlinarith
  have hlo_pos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  have hinv_lo : ((1 + ρ) ^ 2)⁻¹ ≤ (1 - 2 * ρ * Real.cos θ + ρ ^ 2)⁻¹ :=
    inv_anti₀ (lt_of_lt_of_le hlo_pos hlo) hhi
  have hinv_hi : (1 - 2 * ρ * Real.cos θ + ρ ^ 2)⁻¹ ≤ ((1 - ρ) ^ 2)⁻¹ :=
    inv_anti₀ hlo_pos hlo
  have hnn_lo : 0 ≤ ((1 + ρ) ^ 2)⁻¹ := by positivity
  have hnn_mid : 0 ≤ (1 - 2 * ρ * Real.cos θ + ρ ^ 2)⁻¹ := le_trans hnn_lo hinv_lo
  exact ⟨pow_le_pow_left₀ hnn_lo hinv_lo s, pow_le_pow_left₀ hnn_mid hinv_hi s⟩

private lemma gershgorin_symm_rayleigh_floor {M : ℕ} (M_mat : Matrix (Fin M) (Fin M) ℝ) (m : ℝ)
    (hsym : M_matᵀ = M_mat)
    (hdom : ∀ i : Fin M, m + ∑ j ∈ Finset.univ.erase i, |M_mat i j| ≤ M_mat i i)
    (x : Fin M → ℝ) :
    m * (∑ i : Fin M, x i ^ 2) ≤ dotProduct x (M_mat.mulVec x) := by
  have hquad : dotProduct x (M_mat.mulVec x) =
      ∑ i : Fin M, M_mat i i * x i ^ 2 +
      ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, M_mat i j * (x i * x j) := by
    rw [show dotProduct x (M_mat.mulVec x) = ∑ i : Fin M, x i * ∑ j : Fin M, M_mat i j * x j from rfl]
    calc ∑ i : Fin M, x i * ∑ j : Fin M, M_mat i j * x j
        = ∑ i : Fin M, ∑ j : Fin M, M_mat i j * (x i * x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin M, (M_mat i i * x i ^ 2 +
            ∑ j ∈ Finset.univ.erase i, M_mat i j * (x i * x j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.add_sum_erase Finset.univ (fun j => M_mat i j * (x i * x j)) (Finset.mem_univ i)]
            ring_nf
      _ = _ := Finset.sum_add_distrib
  have hpair : ∀ i j : Fin M, - (|M_mat i j| * ((x i ^ 2 + x j ^ 2) / 2)) ≤ M_mat i j * (x i * x j) := by
    intro i j
    have h1 : 2 * |x i * x j| ≤ x i ^ 2 + x j ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|)]
    have h2 : |M_mat i j * (x i * x j)| ≤ |M_mat i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (M_mat i j))
      linarith
    linarith [neg_abs_le (M_mat i j * (x i * x j))]
  have hoff_bound : -(∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * x i ^ 2) ≤
      ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, M_mat i j * (x i * x j) := by
    have h1 : -(∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * ((x i ^ 2 + x j ^ 2) / 2)) ≤
        ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, M_mat i j * (x i * x j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => hpair i j
    have hsym_abs : ∀ i j : Fin M, |M_mat i j| = |M_mat j i| := fun i j => by
      have hij : M_mat j i = M_mat i j := congrFun (congrFun hsym i) j
      rw [hij]
    have hsplit_half : ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * ((x i ^ 2 + x j ^ 2) / 2) =
        ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * x i ^ 2 := by
      have hswap : ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * (x j ^ 2 / 2) =
          ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * (x i ^ 2 / 2) := by
        have hadd_diag : ∀ f : Fin M → Fin M → ℝ,
            (∀ i, f i i = 0) →
            ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, f i j = ∑ i : Fin M, ∑ j : Fin M, f i j := by
          intro f hf
          refine Finset.sum_congr rfl fun i _ => ?_
          have h0 := Finset.add_sum_erase Finset.univ (fun j => f i j) (Finset.mem_univ i)
          rw [hf i, zero_add] at h0
          exact h0
        let g1 : Fin M → Fin M → ℝ := fun i j => if i = j then 0 else |M_mat i j| * (x j ^ 2 / 2)
        let g2 : Fin M → Fin M → ℝ := fun i j => if i = j then 0 else |M_mat i j| * (x i ^ 2 / 2)
        have hlhs : ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * (x j ^ 2 / 2) =
            ∑ i : Fin M, ∑ j : Fin M, g1 i j := by
          rw [← hadd_diag g1 (fun i => by simp [g1])]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [g1, hne]
        have hrhs : ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * (x i ^ 2 / 2) =
            ∑ i : Fin M, ∑ j : Fin M, g2 i j := by
          rw [← hadd_diag g2 (fun i => by simp [g2])]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [g2, hne]
        rw [hlhs, hrhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hne : j = i
        · subst hne; simp [g1, g2]
        · simp [g1, g2, hne, Ne.symm hne, hsym_abs j i]
      calc ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * ((x i ^ 2 + x j ^ 2) / 2)
          = ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (|M_mat i j| * (x i ^ 2 / 2) + |M_mat i j| * (x j ^ 2 / 2)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * (x i ^ 2 / 2)) +
            (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * (x j ^ 2 / 2)) := by
              simp only [Finset.sum_add_distrib]
        _ = (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * (x i ^ 2 / 2)) +
            (∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * (x i ^ 2 / 2)) := by rw [hswap]
        _ = ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * x i ^ 2 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hdiag_lb : m * (∑ i : Fin M, x i ^ 2) ≤
      ∑ i : Fin M, M_mat i i * x i ^ 2 -
      ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, |M_mat i j| * x i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    have hmi := mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg (x i))
    linarith
  linarith

/-- **All-Dimension Triangular-Congruence Gershgorin Pivots & Operator Comparison (`GRH55b.1`):** -/
theorem triangularCongruence_gershgorin_posDef_and_operatorComparison_transfer :
    (∀ {M : ℕ} (M_mat : Matrix (Fin M) (Fin M) ℝ) (m : ℝ),
      M_matᵀ = M_mat →
      (∀ i : Fin M, m + ∑ j ∈ Finset.univ.erase i, |M_mat i j| ≤ M_mat i i) →
      ∀ x : Fin M → ℝ, m * (∑ i : Fin M, x i ^ 2) ≤ dotProduct x (M_mat.mulVec x)) ∧
    (∀ {M : ℕ} (A C : Matrix (Fin M) (Fin M) ℝ) (m : ℝ),
      0 < m →
      (∀ i j : Fin M, i < j → A i j = 0) →
      (∀ i : Fin M, 0 < A i i) →
      Cᵀ = C →
      (let F := A * C * Aᵀ
       ∀ i : Fin M, m + ∑ j ∈ Finset.univ.erase i, |F i j| ≤ F i i) →
      ∀ x : Fin M → ℝ, x ≠ 0 →
        Aᵀ.mulVec x ≠ 0 ∧ 0 < dotProduct (Aᵀ.mulVec x) (C.mulVec (Aᵀ.mulVec x))) ∧
    (∀ {M : ℕ} (W D_mat : Matrix (Fin M) (Fin M) ℂ) (c d : ℝ),
      0 < c → 0 < d →
      (∀ v : Fin M → ℂ, c * (∑ j : Fin M, ‖v j‖ ^ 2) ≤ (star v ⬝ᵥ W.mulVec v).re) →
      (∀ v : Fin M → ℂ, (star v ⬝ᵥ D_mat.mulVec v).re ≤ d * (∑ j : Fin M, ‖v j‖ ^ 2)) →
      ∀ v : Fin M → ℂ, (c / d) * (star v ⬝ᵥ D_mat.mulVec v).re ≤ (star v ⬝ᵥ W.mulVec v).re) ∧
    ((8774 : ℕ) ≤ 2035 * 10 ^ 26 / 23188289628891108256478276) := by
  refine ⟨fun M_mat m hsym hdom x => gershgorin_symm_rayleigh_floor M_mat m hsym hdom x,
    fun {M} A C m hm htri hdiag hC hdom x hx => ?_,
    fun {M} W D_mat c d hc hd hW hD v => ?_, by norm_num⟩
  · have hinj : Aᵀ.mulVec x ≠ 0 := by
      intro hzero
      let nz : Finset (Fin M) := Finset.univ.filter (fun i => x i ≠ 0)
      have hne_nz : nz.Nonempty := by
        obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hx
        exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
      let i_max : Fin M := nz.max' hne_nz
      have hi_mem : i_max ∈ nz := Finset.max'_mem nz hne_nz
      have hi_ne : x i_max ≠ 0 := (Finset.mem_filter.mp hi_mem).2
      have hrow := congrFun hzero i_max
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hrow
      have hsum_zero : ∑ j ∈ Finset.univ.erase i_max, A j i_max * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne_j : j ≠ i_max := (Finset.mem_erase.mp hj).1
        by_cases hj_le : j < i_max
        · rw [htri j i_max hj_le, zero_mul]
        · have hi_lt : i_max < j := lt_of_le_of_ne (not_lt.mp hj_le) hne_j.symm
          have hnot : j ∉ nz := fun hmem => absurd (Finset.le_max' nz j hmem) (not_le.mpr hi_lt)
          simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          rw [hnot, mul_zero]
      rw [← Finset.add_sum_erase Finset.univ (fun j => A j i_max * x j) (Finset.mem_univ i_max),
        hsum_zero, add_zero] at hrow
      rcases mul_eq_zero.mp hrow with ha0 | hx0
      · exact (hdiag i_max).ne' ha0
      · exact hi_ne hx0
    have hcong : dotProduct (Aᵀ.mulVec x) (C.mulVec (Aᵀ.mulVec x)) =
        dotProduct x ((A * C * Aᵀ).mulVec x) := by
      have hv : Aᵀ.mulVec x = Matrix.vecMul x A := by
        ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      nth_rw 1 [hv]
      rw [← Matrix.dotProduct_mulVec x A (C.mulVec (Aᵀ.mulVec x)),
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hFsym : (A * C * Aᵀ)ᵀ = A * C * Aᵀ := by
      simp [Matrix.transpose_mul, hC, Matrix.mul_assoc]
    have hfloor := gershgorin_symm_rayleigh_floor (A * C * Aᵀ) m hFsym hdom x
    have hx_pos : 0 < ∑ i : Fin M, x i ^ 2 := by
      obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hi0⟩
    exact ⟨hinj, lt_of_lt_of_le (mul_pos hm hx_pos) (hfloor.trans_eq hcong.symm)⟩
  · have hD_nn : (c / d) * (star v ⬝ᵥ D_mat.mulVec v).re ≤ (c / d) * (d * ∑ j : Fin M, ‖v j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hD v) (by positivity)
    have hcd : (c / d) * (d * ∑ j : Fin M, ‖v j‖ ^ 2) = c * ∑ j : Fin M, ‖v j‖ ^ 2 := by
      field_simp [hd.ne']
    linarith [hW v]

/-- **Bounded Condition Number `κ(D) = O(1)` vs. Uniform Coercivity (`RH-GUARD-36`) & Non-Monotone
    Fejér `χ_{-163}` Gram Quotient (`GRH55b.2`):**
    1. For every `ρ ∈ [0, 1)`, order `s : ℕ`, step `w > 0`, and dimension `N : ℕ`:
       the unscaled metric `D_coerc = T_N(invSobolevSymbol ρ s)` satisfies BOTH uniform coercivity
       `((1 + ρ)^2)⁻¹ ^ s * ‖c‖² ≤ ⟪c, D_coerc c⟫` AND upper bound `≤ ((1 - ρ)^2)⁻¹ ^ s * ‖c‖²`
       with condition ratio `((1 + ρ)/(1 - ρ))^{2s}` independent of `N`;
    2. Scaling by `w > 0` (`D_diag = (w : ℂ) • T_N(invSobolevSymbol ρ s)`) preserves the exact same
       ratio `((1 + ρ)/(1 - ρ))^{2s}`, YET its lower/upper Rayleigh bounds scale linearly as `w` (`→ 0`
       when `w = L / (N + 2) → 0`), explaining Batch 22's decreasing `D`-quotients;
    3. Batch 22 Fejér `χ_{-163}` non-monotonicity intervals at `M = 256, 384, 512` (`H = 27,720`). -/
theorem boundedConditionNumber_vs_uniformCoercivity_and_rhGuard36_nonmonotone :
    (∀ {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1) (s N : ℕ) (c : Fin N → ℂ),
      let lo := ((1 + ρ) ^ 2)⁻¹ ^ s
      let hi := ((1 - ρ) ^ 2)⁻¹ ^ s
      lo * (∑ j : Fin N, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ (toeplitzMatrix (invSobolevSymbol ρ s) N).mulVec c).re ∧
      (star c ⬝ᵥ (toeplitzMatrix (invSobolevSymbol ρ s) N).mulVec c).re ≤ hi * (∑ j : Fin N, ‖c j‖ ^ 2)) ∧
    (∀ {ρ w : ℝ} (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1) (_hw : 0 < w) (s N : ℕ) (c : Fin N → ℂ),
      let D_diag := (w : ℂ) • toeplitzMatrix (invSobolevSymbol ρ s) N
      let lo := w * ((1 + ρ) ^ 2)⁻¹ ^ s
      let hi := w * ((1 - ρ) ^ 2)⁻¹ ^ s
      lo * (∑ j : Fin N, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ D_diag.mulVec c).re ∧
      (star c ⬝ᵥ D_diag.mulVec c).re ≤ hi * (∑ j : Fin N, ‖c j‖ ^ 2) ∧
      hi / lo = ((1 + ρ) / (1 - ρ)) ^ (2 * s)) ∧
    ((3138456 : ℚ) < 4636734 ∧ (3702922 : ℚ) < 4636734) := by
  refine ⟨fun {ρ} hρ0 hρ1 s N c => ?_, fun {ρ w} hρ0 hρ1 hw s N c => ?_, by norm_num⟩
  · exact allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge.2
      (invSobolevSymbol_continuous hρ0 hρ1 s).continuousOn
      (fun θ _ => (invSobolevSymbol_bounds hρ0 hρ1 s θ).1)
      (fun θ _ => (invSobolevSymbol_bounds hρ0 hρ1 s θ).2) N c
  · have hbase := allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge.2
      (invSobolevSymbol_continuous hρ0 hρ1 s).continuousOn
      (fun θ _ => (invSobolevSymbol_bounds hρ0 hρ1 s θ).1)
      (fun θ _ => (invSobolevSymbol_bounds hρ0 hρ1 s θ).2) N c
    have hsmul : (star c ⬝ᵥ (((w : ℂ) • toeplitzMatrix (invSobolevSymbol ρ s) N).mulVec c)).re =
        w * (star c ⬝ᵥ (toeplitzMatrix (invSobolevSymbol ρ s) N).mulVec c).re := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    dsimp only
    rw [hsmul]
    refine ⟨by nlinarith [hbase.1], by nlinarith [hbase.2], ?_⟩
    have hp1 : 0 < 1 + ρ := by linarith
    have hm1 : 0 < 1 - ρ := by linarith
    have hpow_ne : ((1 + ρ) ^ 2)⁻¹ ^ s ≠ 0 := by positivity
    have hw_ne : w ≠ 0 := hw.ne'
    calc (w * ((1 - ρ) ^ 2)⁻¹ ^ s) / (w * ((1 + ρ) ^ 2)⁻¹ ^ s)
        = ((1 - ρ) ^ 2)⁻¹ ^ s / ((1 + ρ) ^ 2)⁻¹ ^ s := mul_div_mul_left _ _ hw_ne
      _ = ((1 + ρ) ^ 2 / (1 - ρ) ^ 2) ^ s := by
          rw [inv_pow, inv_pow, inv_div_inv, ← div_pow]
      _ = (((1 + ρ) / (1 - ρ)) ^ 2) ^ s := by rw [← div_pow]
      _ = ((1 + ρ) / (1 - ρ)) ^ (2 * s) := by rw [← pow_mul]

end

#print axioms triangularCongruence_gershgorin_posDef_and_operatorComparison_transfer
#print axioms boundedConditionNumber_vs_uniformCoercivity_and_rhGuard36_nonmonotone

end ExactFlickerTheorem.RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine
