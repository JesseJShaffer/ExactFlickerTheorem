module

public import RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge
public import RiemannHypothesis.Research.DirichletEulerTailGRHBridge
public import RiemannHypothesis.Research.RealCharPairedStrip4300AndSiegelEndpointBridge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge

open Complex Matrix Set
open scoped Matrix BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (mobiusUnitInversion mobiusUnitDiskU mobiusUnitDiskU_neg_and_absorber_eq mobiusUnitInversion_kRoot_normSq_sub)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge
  (u085 inOpenCrescent085 inOpenCrescent085_u085_iff erh_crescent_master_exclusion eulerTailBias eulerTailBias_chi4_sign_flips)
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletEulerTailGRHBridge
  (dirichletEulerTail dirichletEulerTail_eq_zero_iff_of_re_pos)
open ExactFlickerTheorem.RiemannHypothesis.Research.RealCharPairedStrip4300AndSiegelEndpointBridge
  (dirichletL_real_stechkin_zero_free_off_real_4300 dirichletL_no_real_zero_iff_endpoint_pos_1100)

@[expose] public section

/-! # Dual `#085` Crescent Exponent Pencil, Flicker Compression, 2D Beltrami Tensor & Euler-Tail Ball Bridge

Quarantined `ℝ`/`ℂ` Stage-10 companion bridge formalizing four unconditional geometric and analytic
building blocks:
1. **Newtonian `1/k` Dual `#085` Crescent Exponent Pencil:** exact equivalences `Re(w) > c ↔`
   tangent disk `‖u085 w - (1 - 1/(2c))‖ < 1/(2c)` and `Re(w) = c ↔` tangent circle, placing
   critical-line powers `k s` on `newtonianCircle085 k` and open-strip powers (`k ≥ 2`) inside
   `newtonianDisk085 k` and `‖u - 1/2‖ < 1/2`.
2. **Unified `#085` Flicker Compression (`flickerCompress`) & Parallax (`flickerParallax`):**
   strictly increasing compression `r ↦ 1 - 1/(1 + r) = Re(u085 (1 + r))` on `[0, ∞) ↦ [0, 1)`,
   aligning integer scales `N` with `1/(N + 1)` pencil centers and `log(1 + x)` scales.
3. **2D Leaf Unit-Disk Beltrami Metric Tensor `A(μ)` (`beltramiTensor μ`):** symmetric unimodular
   (`det A(μ) = 1`) positive-definite `2 × 2` real tensor on `‖μ‖ < 1` with sharp spectral bounds
   `(1 - ‖μ‖)/(1 + ‖μ‖)` and `(1 + ‖μ‖)/(1 - ‖μ‖)` and conditioning `≤ 9` on `‖μ‖ ≤ 1/2`.
   Per `3592105.pdf` §12, `beltramiTensor μ` acts strictly on **2D** Horn-Torus skins / `#085`
   planar domains stacked via `inv3D_cylinder_nested_flog_disjoint`.
4. **Canonical Stage-10 Euler-Tail Unit-Ball / Positive Real-Part Certificate:** unconditional
   `Re(L_{>B}(s, χ)) > 0 ⇒ L(s, χ) ≠ 0` and unit-ball specialization `‖L_{>B}(s, χ) - 1‖ < 1`,
   aligned with the `1/4300` off-real strip, `1/1100` Siegel endpoint test, and `χ_{-4}` sign-flip guard.

**Scientific Scope Note:** Unconditional algebraic/analytic identities proved here (`1/k` pencil,
`flickerCompress`, 2D Beltrami `det A = 1` & condition `≤ 9`, `Re(L_{>B}) > 0 ⇒ L ≠ 0`) are distinct
from the open Stage-10 walls (`C1` signed Weil coercivity all-`M`, `C2` finite Jensen wedge
`0 ≤ n < N_*(d)`, `C3` uniform all-`t` `‖L_{>B(t)} - 1‖ < 1`), without overclaiming RH/GRH/ERH closure
or using defeatist framing. -/

private lemma forall_fin1 {P : Fin 1 → Prop} (h0 : P 0) : ∀ i : Fin 1, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, fun i => i.elim0⟩

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, forall_fin1 h1⟩

-- ============================================================================
-- SECTION 1: NEWTONIAN `1/k` DUAL `#085` CRESCENT EXPONENT PENCIL
-- ============================================================================

/-- Open Newtonian `1/k`-disk `‖u - (1 - 1/k)‖ < 1/k` tangent to `u = 1` inside `#085`. -/
def newtonianDisk085 (k : ℕ) (u : ℂ) : Prop :=
  ‖u - (1 - (1 : ℂ) / (k : ℂ))‖ < 1 / (k : ℝ)

/-- Newtonian `1/k`-circle `‖u - (1 - 1/k)‖ = 1/k` tangent to `u = 1` inside `#085`. -/
def newtonianCircle085 (k : ℕ) (u : ℂ) : Prop :=
  ‖u - (1 - (1 : ℂ) / (k : ℂ))‖ = 1 / (k : ℝ)

private lemma normSq_u085_sub_one_sub (r : ℝ) {w : ℂ} (hw : w ≠ 0) :
    Complex.normSq (u085 w - (1 - (r : ℂ))) - r ^ 2 = (1 - 2 * r * w.re) / Complex.normSq w := by
  have hu : u085 w = -mobiusUnitInversion w := (@mobiusUnitDiskU_neg_and_absorber_eq w 0).1 hw
  have hsub : u085 w - (1 - (r : ℂ)) = -(mobiusUnitInversion w - ((r : ℂ) - 1)) := by rw [hu]; ring
  rw [hsub, Complex.normSq_neg]
  exact mobiusUnitInversion_kRoot_normSq_sub r hw

private lemma norm_sq_u085_sub_radius {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    ‖u085 w - (1 - ((1 / (2 * c) : ℝ) : ℂ))‖ ^ 2 - (1 / (2 * c)) ^ 2 =
      2 * (1 / (2 * c)) * (c - w.re) / Complex.normSq w := by
  let r : ℝ := 1 / (2 * c)
  have h2rc : 2 * r * c = 1 :=
    (show 2 * r * c = 1 / (2 * c) * (2 * c) by dsimp only [r]; ring).trans
      (div_mul_cancel₀ 1 (mul_pos two_pos hc).ne')
  have hnum : 1 - 2 * r * w.re = 2 * r * (c - w.re) := by
    calc 1 - 2 * r * w.re = 2 * r * c - 2 * r * w.re := by rw [h2rc]
      _ = 2 * r * (c - w.re) := by ring
  have hdef := normSq_u085_sub_one_sub r hw
  rw [Complex.normSq_eq_norm_sq, hnum] at hdef
  exact hdef

/-- Exact half-plane to tangent-disk equivalence under `u085 w = 1 - 1 / w` for any `c > 0`. -/
theorem u085_re_gt_iff_disk {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    c < w.re ↔ ‖u085 w - (1 - ((1 / (2 * c) : ℝ) : ℂ))‖ < 1 / (2 * c) := by
  let r : ℝ := 1 / (2 * c)
  have hr : 0 < r := div_pos one_pos (mul_pos two_pos hc)
  have hns_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have hdef : ‖u085 w - (1 - (r : ℂ))‖ ^ 2 - r ^ 2 =
      2 * r * (c - w.re) / Complex.normSq w := norm_sq_u085_sub_radius hc hw
  change c < w.re ↔ ‖u085 w - (1 - (r : ℂ))‖ < r
  constructor
  · intro hcw
    have hneg_div : 2 * r * (c - w.re) / Complex.normSq w < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hns_pos
    have hsq : ‖u085 w - (1 - (r : ℂ))‖ ^ 2 < r ^ 2 := by linarith
    nlinarith [norm_nonneg (u085 w - (1 - (r : ℂ))), hr]
  · intro hlt
    have hsq : ‖u085 w - (1 - (r : ℂ))‖ ^ 2 < r ^ 2 := by
      nlinarith [norm_nonneg (u085 w - (1 - (r : ℂ))), hr]
    have hneg_div : 2 * r * (c - w.re) / Complex.normSq w < 0 := by linarith
    have hneg_num : 2 * r * (c - w.re) < 0 := by
      rw [← div_mul_cancel₀ (2 * r * (c - w.re)) hns_pos.ne']
      exact mul_neg_of_neg_of_pos hneg_div hns_pos
    nlinarith

/-- Exact vertical-line to tangent-circle equivalence under `u085 w = 1 - 1 / w` for any `c > 0`. -/
theorem u085_re_eq_iff_circle {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    w.re = c ↔ ‖u085 w - (1 - ((1 / (2 * c) : ℝ) : ℂ))‖ = 1 / (2 * c) := by
  let r : ℝ := 1 / (2 * c)
  have hr : 0 < r := div_pos one_pos (mul_pos two_pos hc)
  have hns_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have hdef : ‖u085 w - (1 - (r : ℂ))‖ ^ 2 - r ^ 2 =
      2 * r * (c - w.re) / Complex.normSq w := norm_sq_u085_sub_radius hc hw
  change w.re = c ↔ ‖u085 w - (1 - (r : ℂ))‖ = r
  constructor
  · intro hre
    rw [hre, sub_self, mul_zero, zero_div] at hdef
    have hsq : ‖u085 w - (1 - (r : ℂ))‖ ^ 2 = r ^ 2 := by linarith
    exact le_antisymm (by nlinarith [norm_nonneg (u085 w - (1 - (r : ℂ))), hr])
      (by nlinarith [norm_nonneg (u085 w - (1 - (r : ℂ))), hr])
  · intro heq
    rw [heq, sub_self] at hdef
    have hmul0 : 2 * r * (c - w.re) = 0 :=
      (div_eq_zero_iff.mp hdef.symm).resolve_right hns_pos.ne'
    have hcw : c - w.re = 0 := (mul_eq_zero.mp hmul0).resolve_left (mul_pos two_pos hr).ne'
    linarith

/-- **Newtonian `1/k` Dual `#085` Crescent Exponent Pencil:**
    Critical-line powers `k s` (`k ≥ 1`) lie on `newtonianCircle085 k`, while open-strip powers
    (`1/2 < Re(s) < 1`, `k ≥ 2`) fall strictly inside `newtonianDisk085 k` and `‖u - 1/2‖ < 1/2`. -/
theorem u085_newtonian_exponent_pencil :
    (∀ {s : ℂ}, s ≠ 0 → s.re = 1 / 2 →
      (∀ {k : ℕ}, 1 ≤ k → newtonianCircle085 k (u085 ((k : ℂ) * s))) ∧
      ‖u085 s‖ = 1 ∧
      ‖u085 ((2 : ℂ) * s) - (1 / 2 : ℂ)‖ = 1 / 2) ∧
    (∀ {s : ℂ}, 1 / 2 < s.re → s.re < 1 →
      inOpenCrescent085 (u085 s) ∧
      ∀ {k : ℕ}, 2 ≤ k →
        newtonianDisk085 k (u085 ((k : ℂ) * s)) ∧
        ‖u085 ((k : ℂ) * s) - (1 / 2 : ℂ)‖ < 1 / 2 ∧
        ¬ inOpenCrescent085 (u085 ((k : ℂ) * s))) := by
  constructor
  · intro s hs hre
    have hcirc_all : ∀ {k : ℕ}, 1 ≤ k → newtonianCircle085 k (u085 ((k : ℂ) * s)) := by
      intro k hk
      have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hw : (k : ℂ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne') hs
      have hw_re : ((k : ℂ) * s).re = (k : ℝ) / 2 := by
        rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hre]; ring
      have hcirc := (u085_re_eq_iff_circle (by linarith : 0 < (k : ℝ) / 2) hw).mp hw_re
      rw [show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] at hcirc
      exact hcirc
    have h1 : ‖u085 s‖ = 1 := by
      have h := hcirc_all (k := 1) le_rfl
      unfold newtonianCircle085 at h
      simp only [Nat.cast_one, one_mul, div_one, sub_self, sub_zero] at h
      exact h
    have h2 : ‖u085 ((2 : ℂ) * s) - (1 / 2 : ℂ)‖ = 1 / 2 := by
      have h := hcirc_all (k := 2) (by norm_num)
      have hsub2 : (1 : ℂ) - (1 : ℂ) / (2 : ℂ) = (1 / 2 : ℂ) := by ring
      unfold newtonianCircle085 at h
      simp only [Nat.cast_ofNat, hsub2] at h
      exact h
    exact ⟨hcirc_all, h1, h2⟩
  · intro s hs_lo hs_hi
    have hs : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_lo; linarith
    refine ⟨(inOpenCrescent085_u085_iff hs).mpr ⟨hs_lo, hs_hi⟩, fun {k} hk => ?_⟩
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_two hk
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hw : (k : ℂ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne') hs
    have hw_re : ((k : ℂ) * s).re = (k : ℝ) * s.re := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hdisk : newtonianDisk085 k (u085 ((k : ℂ) * s)) := by
      have hd := (u085_re_gt_iff_disk (by linarith : 0 < (k : ℝ) / 2) hw).mp (by rw [hw_re]; nlinarith)
      rw [show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] at hd
      exact hd
    have hdisk1 : ‖u085 ((k : ℂ) * s) - (1 / 2 : ℂ)‖ < 1 / 2 := by
      have hd1 := (u085_re_gt_iff_disk one_pos hw).mp (by rw [hw_re]; nlinarith)
      have h_half_R : (1 : ℝ) / (2 * 1) = 1 / 2 := by ring
      have h_half_C : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
      rw [h_half_R, h_half_C] at hd1
      exact hd1
    exact ⟨hdisk, hdisk1, fun hcr => by linarith [hcr.2, hdisk1]⟩

-- ============================================================================
-- SECTION 2: UNIFIED `#085` FLICKER COMPRESSION MAP & `log`–`Flog` PARALLAX
-- ============================================================================

/-- Unified `#085` flicker compression map `r ↦ 1 - 1 / (1 + r)` sending `[0, ∞) ↦ [0, 1)`. -/
noncomputable def flickerCompress (r : ℝ) : ℝ := 1 - 1 / (1 + r)

/-- Exact flicker parallax difference `flickerCompress r₂ - flickerCompress r₁`. -/
noncomputable def flickerParallax (r₁ r₂ : ℝ) : ℝ := flickerCompress r₂ - flickerCompress r₁

/-- Exact real-axis alignment `flickerCompress r = Re(u085 (1 + r))` and `[0, 1)` range lock. -/
theorem flickerCompress_eq_u085_re {r : ℝ} (hr : 0 ≤ r) :
    flickerCompress r = (u085 ((1 + r : ℝ) : ℂ)).re ∧
    0 ≤ flickerCompress r ∧ flickerCompress r < 1 := by
  have hpos : 0 < 1 + r := by linarith
  have heq : flickerCompress r = (u085 ((1 + r : ℝ) : ℂ)).re := by
    have hdiv : ((1 / (1 + r) : ℝ) : ℂ) = 1 / ((1 + r : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_one]
    unfold flickerCompress u085
    rw [Complex.sub_re, Complex.one_re, ← hdiv, Complex.ofReal_re]
  have hle1 : 1 / (1 + r) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hdiv_pos : 0 < 1 / (1 + r) := div_pos one_pos hpos
  exact ⟨heq, by unfold flickerCompress; linarith, by unfold flickerCompress; linarith⟩

/-- Strict monotonicity of `flickerCompress` on `[0, ∞)`. -/
theorem flickerCompress_strictMono : StrictMonoOn flickerCompress (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) ≤ a := ha
  have hb0 : (0 : ℝ) ≤ b := hb
  have hlt : 1 / (1 + b) < 1 / (1 + a) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  unfold flickerCompress; linarith

/-- Natural integer scales `N` map to the Newtonian `1/(N + 1)` pencil centers `1 - 1/(N + 1)`. -/
theorem flickerCompress_nat_eq_pencilCenter (N : ℕ) :
    flickerCompress (N : ℝ) = 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
  unfold flickerCompress; rw [Nat.cast_add, Nat.cast_one, add_comm (N : ℝ) 1]

/-- Shifted-log compression identity and `[0, 1)` range for `Real.log (1 + x)` (`x ≥ 0`). -/
theorem flickerCompress_siLog_eq {x : ℝ} (hx : 0 ≤ x) :
    flickerCompress (Real.log (1 + x)) = 1 - 1 / (1 + Real.log (1 + x)) ∧
    0 ≤ flickerCompress (Real.log (1 + x)) ∧
    flickerCompress (Real.log (1 + x)) < 1 := by
  have h := flickerCompress_eq_u085_re (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + x))
  exact ⟨rfl, h.2.1, h.2.2⟩

/-- Exact reciprocal-difference form and `(0, 1)` positivity of `flickerParallax`. -/
theorem flickerParallax_eq_sub_inv {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    flickerParallax r₁ r₂ = 1 / (1 + r₁) - 1 / (1 + r₂) ∧
    (r₁ < r₂ → 0 < flickerParallax r₁ r₂ ∧ flickerParallax r₁ r₂ < 1) := by
  refine ⟨by unfold flickerParallax flickerCompress; ring, fun hlt => ?_⟩
  have h1 := flickerCompress_eq_u085_re hr₁
  have h2 := flickerCompress_eq_u085_re hr₂
  have hmono := flickerCompress_strictMono (Set.mem_Ici.mpr hr₁) (Set.mem_Ici.mpr hr₂) hlt
  unfold flickerParallax
  exact ⟨by linarith, by linarith [h1.2.1, h2.2.2]⟩

/-- Unit-interval ceiling `flickerCompress r ≤ 1/2` for all `r ∈ [0, 1]`. -/
theorem flickerCompress_le_half_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    flickerCompress r ≤ 1 / 2 := by
  have hdiv : 1 / (2 : ℝ) ≤ 1 / (1 + r) := by
    rw [div_le_div_iff₀ two_pos (by linarith : 0 < 1 + r)]; linarith
  unfold flickerCompress; linarith

-- ============================================================================
-- SECTION 3: 2D LEAF BELTRAMI METRIC TENSOR `A(μ)` & CAYLEY CONDITIONING
-- ============================================================================

/-- 2D leaf Beltrami metric tensor `A(μ)` on a planar `#085` domain or Horn-Torus skin (`‖μ‖ < 1`). -/
noncomputable def beltramiTensor (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - Complex.normSq μ)⁻¹ • !![Complex.normSq (1 - μ), -2 * μ.im; -2 * μ.im, Complex.normSq (1 + μ)]

private lemma beltramiTensor_entries (μ : ℂ) :
    beltramiTensor μ 0 0 = (1 - Complex.normSq μ)⁻¹ * Complex.normSq (1 - μ) ∧
    beltramiTensor μ 0 1 = (1 - Complex.normSq μ)⁻¹ * (-2 * μ.im) ∧
    beltramiTensor μ 1 0 = (1 - Complex.normSq μ)⁻¹ * (-2 * μ.im) ∧
    beltramiTensor μ 1 1 = (1 - Complex.normSq μ)⁻¹ * Complex.normSq (1 + μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [beltramiTensor]

/-- Symmetry `A(μ)ᵀ = A(μ)` of the 2D Beltrami tensor. -/
theorem beltramiTensor_symm (μ : ℂ) : (beltramiTensor μ)ᵀ = beltramiTensor μ := by
  obtain ⟨_, h01, h10, _⟩ := beltramiTensor_entries μ
  apply Matrix.ext
  refine forall_fin2 (forall_fin2 rfl ?_) (forall_fin2 ?_ rfl)
  · rw [Matrix.transpose_apply, h10, h01]
  · rw [Matrix.transpose_apply, h01, h10]

/-- Unimodularity `det A(μ) = 1` throughout the open Beltrami unit disk `‖μ‖ < 1`. -/
theorem beltramiTensor_det_eq_one {μ : ℂ} (hμ : ‖μ‖ < 1) : (beltramiTensor μ).det = 1 := by
  have hns_lt : Complex.normSq μ < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg μ]
  have hden : 1 - Complex.normSq μ ≠ 0 := by linarith
  obtain ⟨h00, h01, h10, h11⟩ := beltramiTensor_entries μ
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  have hnum : Complex.normSq (1 - μ) * Complex.normSq (1 + μ) - (-2 * μ.im) * (-2 * μ.im) =
      (1 - Complex.normSq μ) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.one_im]
    ring
  calc (1 - Complex.normSq μ)⁻¹ * Complex.normSq (1 - μ) *
        ((1 - Complex.normSq μ)⁻¹ * Complex.normSq (1 + μ)) -
      (1 - Complex.normSq μ)⁻¹ * (-2 * μ.im) * ((1 - Complex.normSq μ)⁻¹ * (-2 * μ.im))
      = ((1 - Complex.normSq μ)⁻¹) ^ 2 *
          (Complex.normSq (1 - μ) * Complex.normSq (1 + μ) - (-2 * μ.im) * (-2 * μ.im)) := by ring
    _ = ((1 - Complex.normSq μ)⁻¹ * (1 - Complex.normSq μ)) ^ 2 := by rw [hnum, ← mul_pow]
    _ = 1 := by rw [inv_mul_cancel₀ hden, one_pow]

/-- Exact sharp Rayleigh-form bounds and strict positive-definiteness of `beltramiTensor μ`
    for every `‖μ‖ < 1` and `v : Fin 2 → ℝ`. -/
theorem beltramiTensor_quadForm_bounds {μ : ℂ} (hμ : ‖μ‖ < 1) (v : Fin 2 → ℝ) :
    ((1 - ‖μ‖) / (1 + ‖μ‖)) * (v 0 ^ 2 + v 1 ^ 2) ≤ v ⬝ᵥ (beltramiTensor μ).mulVec v ∧
    v ⬝ᵥ (beltramiTensor μ).mulVec v ≤ ((1 + ‖μ‖) / (1 - ‖μ‖)) * (v 0 ^ 2 + v 1 ^ 2) ∧
    (v ≠ 0 → 0 < v ⬝ᵥ (beltramiTensor μ).mulVec v) := by
  let w : ℂ := ⟨v 0, v 1⟩
  have hw_re : w.re = v 0 := rfl
  have hw_im : w.im = v 1 := rfl
  have hquad : v ⬝ᵥ (beltramiTensor μ).mulVec v =
      (1 - Complex.normSq μ)⁻¹ * Complex.normSq (w - μ * starRingEnd ℂ w) := by
    obtain ⟨h00, h01, h10, h11⟩ := beltramiTensor_entries μ
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, hw_re, hw_im]
    ring
  have h1m : 0 < 1 - ‖μ‖ := by linarith
  have h1p : 0 < 1 + ‖μ‖ := by linarith [norm_nonneg μ]
  have hden_eq : 1 - Complex.normSq μ = (1 - ‖μ‖) * (1 + ‖μ‖) := by
    rw [Complex.normSq_eq_norm_sq]; ring
  have hden_pos : 0 < 1 - Complex.normSq μ := by rw [hden_eq]; exact mul_pos h1m h1p
  have hw_sq : ‖w‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_re, hw_im]; ring
  have hup_n : ‖w - μ * starRingEnd ℂ w‖ ≤ (1 + ‖μ‖) * ‖w‖ := by
    calc ‖w - μ * starRingEnd ℂ w‖
        ≤ ‖w‖ + ‖μ * starRingEnd ℂ w‖ := norm_sub_le w (μ * starRingEnd ℂ w)
      _ = (1 + ‖μ‖) * ‖w‖ := by rw [norm_mul, Complex.norm_conj]; ring
  have hlo_n : (1 - ‖μ‖) * ‖w‖ ≤ ‖w - μ * starRingEnd ℂ w‖ := by
    have hrev := norm_sub_norm_le w (μ * starRingEnd ℂ w)
    rw [norm_mul, Complex.norm_conj] at hrev; linarith
  have hlo_sq : ((1 - ‖μ‖) * ‖w‖) ^ 2 ≤ Complex.normSq (w - μ * starRingEnd ℂ w) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hlo_n, mul_nonneg h1m.le (norm_nonneg w), norm_nonneg (w - μ * starRingEnd ℂ w)]
  have hup_sq : Complex.normSq (w - μ * starRingEnd ℂ w) ≤ ((1 + ‖μ‖) * ‖w‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hup_n, mul_nonneg h1p.le (norm_nonneg w), norm_nonneg (w - μ * starRingEnd ℂ w)]
  have hlhs : ((1 - ‖μ‖) / (1 + ‖μ‖)) * ‖w‖ ^ 2 =
      (1 - Complex.normSq μ)⁻¹ * ((1 - ‖μ‖) * ‖w‖) ^ 2 := by
    rw [hden_eq, ← div_eq_inv_mul, div_mul_eq_mul_div,
      div_eq_div_iff h1p.ne' (mul_ne_zero h1m.ne' h1p.ne')]; ring
  have hrhs : ((1 + ‖μ‖) / (1 - ‖μ‖)) * ‖w‖ ^ 2 =
      (1 - Complex.normSq μ)⁻¹ * ((1 + ‖μ‖) * ‖w‖) ^ 2 := by
    rw [hden_eq, ← div_eq_inv_mul, div_mul_eq_mul_div,
      div_eq_div_iff h1m.ne' (mul_ne_zero h1m.ne' h1p.ne')]; ring
  have hlower : ((1 - ‖μ‖) / (1 + ‖μ‖)) * (v 0 ^ 2 + v 1 ^ 2) ≤ v ⬝ᵥ (beltramiTensor μ).mulVec v := by
    rw [hquad, ← hw_sq, hlhs]; exact mul_le_mul_of_nonneg_left hlo_sq (inv_nonneg.mpr hden_pos.le)
  have hupper : v ⬝ᵥ (beltramiTensor μ).mulVec v ≤ ((1 + ‖μ‖) / (1 - ‖μ‖)) * (v 0 ^ 2 + v 1 ^ 2) := by
    rw [hquad, ← hw_sq, hrhs]; exact mul_le_mul_of_nonneg_left hup_sq (inv_nonneg.mpr hden_pos.le)
  refine ⟨hlower, hupper, fun hv => ?_⟩
  have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra! hle
    have hv0 : v 0 ^ 2 = 0 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 ^ 2 = 0 := by linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (funext (forall_fin2 (sq_eq_zero_iff.mp hv0) (sq_eq_zero_iff.mp hv1)))
  exact lt_of_lt_of_le (mul_pos (div_pos h1m h1p) hv_pos) hlower

/-- Local-shell Cayley conditioning ceiling: `((1 + ‖μ‖)/(1 - ‖μ‖))² ≤ 9` on `‖μ‖ ≤ 1/2`. -/
theorem beltramiTensor_local_shell_cond_le_nine {μ : ℂ} (hμ : ‖μ‖ ≤ 1 / 2) :
    ((1 + ‖μ‖) / (1 - ‖μ‖)) ^ 2 ≤ 9 := by
  have h1m : 0 < 1 - ‖μ‖ := by linarith
  have hratio_le : (1 + ‖μ‖) / (1 - ‖μ‖) ≤ 3 := by rw [div_le_iff₀ h1m]; linarith
  have hratio_nn : 0 ≤ (1 + ‖μ‖) / (1 - ‖μ‖) := div_nonneg (by linarith [norm_nonneg μ]) h1m.le
  nlinarith

-- ============================================================================
-- SECTION 4: CANONICAL STAGE-10 EULER-TAIL UNIT-BALL & POSITIVE-REAL CERTIFICATE
-- ============================================================================

/-- Positive real part of any finite Euler tail `L_{>B}(s, χ)` excludes a zero on `Re(s) > 0`. -/
theorem dirichletL_ne_zero_of_eulerTail_re_pos {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (B : ℕ) {s : ℂ} (hs : 0 < s.re)
    (hre : 0 < (dirichletEulerTail χ B s).re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hL
  rw [(dirichletEulerTail_eq_zero_iff_of_re_pos χ B hs).mpr hL, Complex.zero_re] at hre
  exact lt_irrefl (0 : ℝ) hre

/-- Unit-ball Euler-tail certificate `‖L_{>B}(s, χ) - 1‖ < 1 ⇒ Re(L_{>B}) > 0 ∧ L(s, χ) ≠ 0`. -/
theorem dirichletL_ne_zero_of_eulerTail_unitBall {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (B : ℕ) {s : ℂ} (hs : 0 < s.re)
    (hball : ‖dirichletEulerTail χ B s - 1‖ < 1) :
    0 < (dirichletEulerTail χ B s).re ∧ DirichletCharacter.LFunction χ s ≠ 0 := by
  have hre_abs : |(dirichletEulerTail χ B s - 1).re| < 1 :=
    (Complex.abs_re_le_norm (dirichletEulerTail χ B s - 1)).trans_lt hball
  rw [Complex.sub_re, Complex.one_re] at hre_abs
  have hre : 0 < (dirichletEulerTail χ B s).re := by linarith [(abs_lt.mp hre_abs).1]
  exact ⟨hre, dirichletL_ne_zero_of_eulerTail_re_pos χ B hs hre⟩

/-- `#085` Open-Crescent Euler-Tail Unit-Ball Exclusion (`u085 s ∈ C_{#085}`). -/
theorem dirichletL_crescent_zeroFree_of_eulerTail_unitBall {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (B : ℕ) {s : ℂ} (hs : s ≠ 0)
    (hc : inOpenCrescent085 (u085 s)) (hball : ‖dirichletEulerTail χ B s - 1‖ < 1) :
    1 / 2 < s.re ∧ s.re < 1 ∧ 0 < (dirichletEulerTail χ B s).re ∧
      DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨hs_lo, hs_hi⟩ := erh_crescent_master_exclusion hs hc
  obtain ⟨ht_re, hL⟩ := dirichletL_ne_zero_of_eulerTail_unitBall χ B (by linarith) hball
  exact ⟨hs_lo, hs_hi, ht_re, hL⟩

/-- **Stage-10 Canonical Euler-Tail Alignment Package (`14A-M1`):**
    Combines positive-real-part and `#085`-crescent unit-ball Euler-tail exclusion with the
    unconditional `1/4300` off-real Stechkin strip, `1/1100` Siegel endpoint test, and `χ_{-4}`
    Euler-tail sign-flip guard. -/
theorem stage10_c3_canonical_eulerTail_alignment :
    (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℕ) {s : ℂ},
      0 < s.re → 0 < (dirichletEulerTail χ B s).re → DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℕ) {s : ℂ},
      s ≠ 0 → inOpenCrescent085 (u085 s) → ‖dirichletEulerTail χ B s - 1‖ < 1 →
        1 / 2 < s.re ∧ s.re < 1 ∧ 0 < (dirichletEulerTail χ B s).re ∧
          DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N},
      χ ^ 2 = 1 → χ ≠ 1 → ∀ {s : ℂ}, s.im ≠ 0 →
        1 - 1 / (4300 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re →
          DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N},
      χ ^ 2 = 1 → χ ≠ 1 → ∀ {b : ℝ},
        1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ b → b ≤ 1 →
          ((∀ x ∈ Set.Icc b 1, DirichletCharacter.LFunction χ (x : ℂ) ≠ 0) ↔
            0 < (DirichletCharacter.LFunction χ (b : ℂ)).re)) ∧
    (∀ {L : ℝ}, 915 / 1000 < L → L < 9165 / 10000 →
      0 < eulerTailBias L (1 - (-1 : ℝ) / 3 ^ 2) ∧
      eulerTailBias L ((1 - (-1 : ℝ) / 3 ^ 2) * (1 - (1 : ℝ) / 5 ^ 2)) < 0 ∧
      0 < eulerTailBias L
        ((1 - (-1 : ℝ) / 3 ^ 2) * (1 - (1 : ℝ) / 5 ^ 2) *
          (1 - (-1 : ℝ) / 7 ^ 2) * (1 - (-1 : ℝ) / 11 ^ 2)) ∧
      eulerTailBias L
        ((1 - (-1 : ℝ) / 3 ^ 2) * (1 - (1 : ℝ) / 5 ^ 2) *
          (1 - (-1 : ℝ) / 7 ^ 2) * (1 - (-1 : ℝ) / 11 ^ 2) * (1 - (1 : ℝ) / 13 ^ 2)) < 0) :=
  ⟨fun {_} _ χ B {_} hs hre => dirichletL_ne_zero_of_eulerTail_re_pos χ B hs hre,
   fun {_} _ χ B {_} hs hc hball => dirichletL_crescent_zeroFree_of_eulerTail_unitBall χ B hs hc hball,
   fun {_} _ {_} hχ2 hχ {_} ht hs => dirichletL_real_stechkin_zero_free_off_real_4300 hχ2 hχ ht hs,
   fun {_} _ {_} hχ2 hχ {_} hb hb1 => dirichletL_no_real_zero_iff_endpoint_pos_1100 hχ2 hχ hb hb1,
   fun hlo hhi => eulerTailBias_chi4_sign_flips hlo hhi⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
