module

public import RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
public import RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem
public import RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiLogDerivAndBLEnvelope

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope

@[expose] public section

-- ============================================================================
-- SECTION 1: EXPLICIT `L'(u)`, `L''(u)` FORMULAS & TWO-SIDED SANDWICH ON `[0, ∞)`
-- ============================================================================

private theorem hasDerivAt_polyaXVar_xi (u : ℝ) : HasDerivAt polyaXVar (2 * polyaXVar u) u := by
  unfold polyaXVar
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  refine (h2.exp.const_mul Real.pi).congr_deriv ?_; ring
private theorem hasDerivAt_polyaYVar_xi (u : ℝ) : HasDerivAt polyaYVar (2 * polyaXVar u) u := by
  unfold polyaYVar; simpa using (hasDerivAt_polyaXVar_xi u).sub_const (3 / 2 : ℝ)
private theorem polyaTerm0_eq_xi (u : ℝ) :
    polyaTerm 0 u = 8 * Real.exp (u / 2) * polyaXVar u * polyaYVar u * Real.exp (-polyaXVar u) := by
  unfold polyaTerm polyaYVar polyaXVar; dsimp only; simp only [Nat.zero_add, Nat.cast_one, one_pow, mul_one]; ring

/-- Explicit 1st and 2nd derivative identities for `L(u) = log(polyaKernelPhi u)` on `u > -1/10`. -/
theorem xi_log_deriv12_formulas {u : ℝ} (hu : -(1 / 10 : ℝ) < u) :
    let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
    deriv L u = 9 / 2 + 3 / polyaYVar u - 2 * polyaXVar u +
      polyaRSeries 1 u / (1 + polyaRSeries 0 u) ∧
    iteratedDeriv 2 L u = -6 * polyaXVar u / polyaYVar u ^ 2 - 4 * polyaXVar u +
      (polyaRSeries 2 u * (1 + polyaRSeries 0 u) - polyaRSeries 1 u ^ 2) /
        (1 + polyaRSeries 0 u) ^ 2 := by
  dsimp only
  let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
  let L1d1 : ℝ → ℝ := fun t => 9 / 2 + 3 / polyaYVar t - 2 * polyaXVar t
  let L1d2 : ℝ → ℝ := fun t => -6 * polyaXVar t / polyaYVar t ^ 2 - 4 * polyaXVar t
  let D1 : ℝ → ℝ := fun t => polyaRSeries 1 t / (1 + polyaRSeries 0 t)
  let D2 : ℝ → ℝ := fun t => (polyaRSeries 2 t * (1 + polyaRSeries 0 t) - polyaRSeries 1 t ^ 2) /
    (1 + polyaRSeries 0 t) ^ 2
  have hL_d1 : ∀ t, -(1 / 10 : ℝ) < t → HasDerivAt L (L1d1 t + D1 t) t := fun t ht => by
    have ⟨hT0, hR0, _⟩ := polyaKernelPhi_eq_term0_mul_one_add_R ht
    have ⟨_, hR1, _, _, _⟩ := polyaRSeries_summable_and_hasDerivAt ht
    have hy_ne : polyaYVar t ≠ 0 := by linarith [(polyaXVar_ge_five_halves ht).2]
    have h1R_ne : 1 + polyaRSeries 0 t ≠ 0 := by linarith
    have heq : ∀ᶠ s in 𝓝 t, L s = Real.log (polyaTerm 0 s) + Real.log (1 + polyaRSeries 0 s) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      have ⟨hT, hR, hphi⟩ := polyaKernelPhi_eq_term0_mul_one_add_R hs
      dsimp only [L]; rw [hphi, Real.log_mul hT.ne' (by linarith)]
    have hlogT0 : HasDerivAt (fun s => Real.log (polyaTerm 0 s)) (L1d1 t) t := by
      have hx := hasDerivAt_polyaXVar_xi t
      have hy := hasDerivAt_polyaYVar_xi t
      have he1 : HasDerivAt (fun s => 8 * Real.exp (s / 2)) (4 * Real.exp (t / 2)) t := by
        have ht2 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
        refine (ht2.exp.const_mul 8).congr_deriv ?_; ring
      have hprod := (((he1.mul hx).mul hy).mul hx.neg.exp)
      have hlog := (hprod.congr_of_eventuallyEq (Eventually.of_forall polyaTerm0_eq_xi)).log hT0.ne'
      refine hlog.congr_deriv ?_
      rw [polyaTerm0_eq_xi t]
      have hx_ne : polyaXVar t ≠ 0 := by linarith [(polyaXVar_ge_five_halves ht).1]
      dsimp only [L1d1]; simp only [Pi.mul_apply, Pi.neg_apply]
      field_simp [hx_ne, hy_ne, (Real.exp_pos (t / 2)).ne', (Real.exp_pos (-polyaXVar t)).ne']
      have hxy : polyaYVar t = polyaXVar t - 3 / 2 := rfl
      rw [hxy]; ring
    exact (hlogT0.add ((hR1.const_add 1).log h1R_ne)).congr_of_eventuallyEq heq
  have hL_d2 : HasDerivAt (deriv L) (L1d2 u + D2 u) u := by
    have ⟨_, hR0, _⟩ := polyaKernelPhi_eq_term0_mul_one_add_R hu
    have ⟨_, hR1, hR2, _, _⟩ := polyaRSeries_summable_and_hasDerivAt hu
    have hy_ne : polyaYVar u ≠ 0 := by linarith [(polyaXVar_ge_five_halves hu).2]
    have h1R_ne : 1 + polyaRSeries 0 u ≠ 0 := by linarith
    have heq : ∀ᶠ s in 𝓝 u, deriv L s = L1d1 s + D1 s := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with s hs; exact (hL_d1 s hs).deriv
    have h1 : HasDerivAt L1d1 (L1d2 u) u := by
      have hx := hasDerivAt_polyaXVar_xi u; have hy := hasDerivAt_polyaYVar_xi u
      refine ((((hasDerivAt_const u (9 / 2 : ℝ)).add ((hasDerivAt_const u (3 : ℝ)).div hy hy_ne)).sub
        (hx.const_mul 2))).congr_deriv ?_
      dsimp only [L1d2]; field_simp [hy_ne]; ring
    have h2 : HasDerivAt D1 (D2 u) u := by
      refine (hR2.div (hR1.const_add 1) h1R_ne).congr_deriv ?_
      dsimp only [D2]; ring
    exact (h1.add h2).congr_of_eventuallyEq heq
  refine ⟨(hL_d1 u hu).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  exact hL_d2.deriv

private theorem exp_one_ge_xi : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
  have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hs
  norm_num at hs; linarith
private theorem exp_two_ge_xi : (7387 / 1000 : ℝ) ≤ Real.exp 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [exp_one_ge_xi]
private theorem exp_four_ge_xi : (5456 / 100 : ℝ) ≤ Real.exp 4 := by
  rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith [exp_two_ge_xi]
private theorem exp_eight_ge_xi : (2976 : ℝ) ≤ Real.exp 8 := by
  rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]; nlinarith [exp_four_ge_xi]
private theorem exp_sixteen_ge_xi : (8750000 : ℝ) ≤ Real.exp 16 := by
  rw [show (16 : ℝ) = 8 + 8 by norm_num, Real.exp_add]; nlinarith [exp_eight_ge_xi]
private theorem exp_twelve_ge_xi : (10 : ℝ) ≤ Real.exp 12 := by
  rw [show (12 : ℝ) = 8 + 4 by norm_num, Real.exp_add]; nlinarith [exp_eight_ge_xi, exp_four_ge_xi]

private theorem exp_3pi_ge_xi : (12000 : ℝ) ≤ Real.exp (3 * 3.1415) := by
  have hf : (1491 / 1000 : ℝ) ≤ Real.exp (2 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
  have h1 : (2976 : ℝ) * (2718 / 1000) * (1491 / 1000) ≤ Real.exp (8 + 1 + 2 / 5) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul exp_eight_ge_xi exp_one_ge_xi (by norm_num) (Real.exp_pos _).le)
      hf (by norm_num) (by positivity)
  exact ((by norm_num : (12000 : ℝ) ≤ 2976 * (2718 / 1000) * (1491 / 1000)).trans h1).trans
    (Real.exp_le_exp.mpr (by norm_num))

private theorem pow_mul_exp_neg_antitone_xi (d : ℕ) {z₀ z : ℝ} (hd : (d : ℝ) ≤ z₀) (hle : z₀ ≤ z) :
    z ^ d * Real.exp (-z) ≤ z₀ ^ d * Real.exp (-z₀) := by
  have hanti : AntitoneOn (fun t : ℝ => t ^ d * Real.exp (-t)) (Set.Ici (d : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      ((continuous_pow d).mul (Real.continuous_exp.comp continuous_neg)).continuousOn
      (fun t _ => ((hasDerivAt_pow d t).mul ((hasDerivAt_id t).neg.exp)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have hder : HasDerivAt (fun x : ℝ => x ^ d * Real.exp (-x))
        ((d : ℝ) * t ^ (d - 1) * Real.exp (-t) + t ^ d * (Real.exp (-t) * -1)) t :=
      (hasDerivAt_pow d t).mul ((hasDerivAt_id t).neg.exp)
    rw [hder.deriv]
    have ht_gt : (d : ℝ) < t := by simpa [interior_Ici] using ht
    cases d with
    | zero => simp; linarith [Real.exp_pos (-t)]
    | succ d =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      push_cast at ht_gt
      have ht0 : 0 ≤ t := by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith only [this, ht_gt]
      have hp : 0 ≤ t ^ d * Real.exp (-t) := mul_nonneg (pow_nonneg ht0 d) (Real.exp_pos _).le
      have hfac : ((d : ℝ) + 1) * t ^ d * Real.exp (-t) + t ^ (d + 1) * (Real.exp (-t) * -1) =
          (((d : ℝ) + 1) - t) * (t ^ d * Real.exp (-t)) := by rw [pow_succ']; ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht_gt]) hp
  exact hanti hd (hd.trans hle) hle

private theorem xi_qTerm_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 < polyaQTerm 0 u ∧ polyaQTerm 0 u ≤ 1 ∧
    polyaQTerm 1 u < 0 ∧ |polyaQTerm 1 u| ≤ 3 ∧
    0 < polyaQTerm 2 u ∧ polyaQTerm 2 u ≤ 14 := by
  have ⟨hx, hy⟩ := polyaXVar_ge_pi_d4 hu
  set x := polyaXVar u; set y := polyaYVar u
  have hy_pos : 0 < y := by linarith
  have hxy : x = y + 3 / 2 := by unfold y polyaYVar; ring
  set v : ℝ := 1 / y
  have hv_pos : 0 < v := by positivity
  have hv_le : v ≤ 61 / 100 := (one_div_le_one_div_of_le (by norm_num) hy.le).trans (by norm_num)
  have hq0 : polyaQTerm 0 u = v := by simp only [polyaQTerm, polyaQPoly, v, y]; ring
  have hq1 : polyaQTerm 1 u = -(2 * v + 3 * v ^ 2) := by
    simp only [polyaQTerm, polyaQPoly, v]
    change (-1 : ℝ) ^ 1 * (2 * x) / y ^ (1 + 1) = -(2 * (1 / y) + 3 * (1 / y) ^ 2)
    rw [hxy]; field_simp [hy_pos.ne']
  have hq2 : polyaQTerm 2 u = 4 * v + 18 * v ^ 2 + 18 * v ^ 3 := by
    simp only [polyaQTerm, polyaQPoly, v]
    change (-1 : ℝ) ^ 2 * (6 * x + 4 * x ^ 2) / y ^ (2 + 1) = 4 * (1 / y) + 18 * (1 / y) ^ 2 + 18 * (1 / y) ^ 3
    rw [hxy]; field_simp [hy_pos.ne']; ring
  have hp2 : v ^ 2 ≤ (61 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hv_pos.le hv_le 2
  have hp3 : v ^ 3 ≤ (61 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hv_pos.le hv_le 3
  rw [hq0, hq1, hq2]
  refine ⟨hv_pos, by linarith, by nlinarith [hv_pos, sq_nonneg v], ?_, by positivity, by linarith⟩
  rw [abs_neg, abs_of_pos (by positivity)]; linarith

/-- Tight `x`-weighted perturbation bounds on `polyaRSeries 0..2` for ALL `u ≥ 0`:
    `0 < R ≤ 1`, `R' ≤ 0`, `0 ≤ R''`, `x * |R'| ≤ 3`, and `x * R'' ≤ 6`. -/
theorem xi_rSeries_weighted_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 < polyaRSeries 0 u ∧ polyaRSeries 0 u ≤ 1 ∧
    polyaRSeries 1 u ≤ 0 ∧ 0 ≤ polyaRSeries 2 u ∧
    polyaXVar u * |polyaRSeries 1 u| ≤ 3 ∧
    polyaXVar u * polyaRSeries 2 u ≤ 6 := by
  have hu' : -(1 / 10 : ℝ) < u := by linarith
  have ⟨hx, hy⟩ := polyaXVar_ge_pi_d4 hu
  have ⟨hq0_pos, hq0_le, hq1_neg, hq1_abs, hq2_pos, hq2_le⟩ := xi_qTerm_bounds hu
  have hsum := (polyaRSeries_summable_and_hasDerivAt hu').1
  set x := polyaXVar u
  have hx_pos : 0 < x := by linarith
  -- Sign of each term `polyaRTerm j k u` for `j = 1, 2`
  have hterm_signs : ∀ k : ℕ, polyaRTerm 1 k u ≤ 0 ∧ 0 ≤ polyaRTerm 2 k u := fun k => by
    have ha := (polyaAShift_ge k).1
    set z := polyaAShift k * x
    have hz9 : 9 ≤ z := by dsimp only [z]; nlinarith
    have he0 : 0 < polyaETerm 0 (polyaAShift k) u := by
      unfold polyaETerm polyaEPoly; norm_num; exact Real.exp_pos _
    have he1 : polyaETerm 1 (polyaAShift k) u < 0 := by
      unfold polyaETerm polyaEPoly; norm_num; exact mul_pos (by linarith) (Real.exp_pos _)
    have he2 : 0 < polyaETerm 2 (polyaAShift k) u := by
      unfold polyaETerm polyaEPoly; norm_num; exact mul_pos (by nlinarith) (Real.exp_pos _)
    have hc : 0 < (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2 * polyaAShift k := by positivity
    have hm4 : 0 < ((k + 2 : ℕ) : ℝ) ^ 4 := by positivity
    refine ⟨?_, ?_⟩
    · simp only [polyaRTerm]
      have hs : polyaQTerm 1 u * polyaETerm 0 (polyaAShift k) u + polyaQTerm 0 u * polyaETerm 1 (polyaAShift k) u < 0 :=
        by linarith only [mul_neg_of_neg_of_pos hq1_neg he0, mul_neg_of_pos_of_neg hq0_pos he1]
      linarith only [mul_neg_of_pos_of_neg hm4 he1, mul_neg_of_pos_of_neg hc hs]
    · simp only [polyaRTerm]
      have hs : 0 < polyaQTerm 2 u * polyaETerm 0 (polyaAShift k) u + 2 * polyaQTerm 1 u * polyaETerm 1 (polyaAShift k) u +
          polyaQTerm 0 u * polyaETerm 2 (polyaAShift k) u :=
        by linarith only [mul_pos hq2_pos he0, mul_pos_of_neg_of_neg hq1_neg he1, mul_pos hq0_pos he2]
      linarith only [mul_pos hm4 he2, mul_pos hc hs]
  have hR0_pos : 0 < polyaRSeries 0 u := (polyaKernelPhi_eq_term0_mul_one_add_R hu').2.1
  have hR1_np : polyaRSeries 1 u ≤ 0 := tsum_nonpos fun k => (hterm_signs k).1
  have hR2_nn : 0 ≤ polyaRSeries 2 u := tsum_nonneg fun k => (hterm_signs k).2
  -- Tail sum `∑_{k≥0} z_{k+1}^7 * exp(-z_{k+1}) ≤ 2`
  have hz7_term : ∀ k : ℕ,
      (polyaAShift (k + 1) * x) ^ 7 * Real.exp (-(polyaAShift (k + 1) * x)) ≤
        (3 ^ 7 * (Nat.factorial 7 : ℝ)) * Real.exp (-16) * (Real.exp (-12)) ^ k := fun k => by
    set z := polyaAShift (k + 1) * x
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ha_k : 8 + 6 * (k : ℝ) ≤ polyaAShift (k + 1) := by unfold polyaAShift; push_cast; nlinarith
    have hz_ge : 0 ≤ z := by dsimp only [z]; nlinarith
    have hsplit : Real.exp (-z) = Real.exp (-(z / 3)) * Real.exp (-(2 * z / 3)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(2 * z / 3)) ≤ Real.exp (-16) * (Real.exp (-12)) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_; dsimp only [z]; nlinarith
    rw [hsplit, ← mul_assoc, mul_assoc (3 ^ 7 * (Nat.factorial 7 : ℝ))]
    exact mul_le_mul (pow_mul_exp_neg_third_le 7 hz_ge) hexp_le (Real.exp_pos _).le (by positivity)
  have hgeo12 : Summable (fun k : ℕ => (Real.exp (-12)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hgeo_val : ∑' k : ℕ, (Real.exp (-12)) ^ k ≤ 10 / 9 := by
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
    have h1 : Real.exp (-12) ≤ 1 / 10 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 12) (by norm_num)]; linarith [exp_twelve_ge_xi]
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hmaj7 : Summable (fun k : ℕ => (3 ^ 7 * (Nat.factorial 7 : ℝ) * Real.exp (-16)) * (Real.exp (-12)) ^ k) :=
    hgeo12.mul_left _
  have hsum_z7 : Summable (fun k : ℕ => (polyaAShift (k + 1) * x) ^ 7 * Real.exp (-(polyaAShift (k + 1) * x))) :=
    Summable.of_nonneg_of_le (fun k => by have := (polyaAShift_ge (k + 1)).1; positivity) hz7_term hmaj7
  have htail_z7 : ∑' k : ℕ, (polyaAShift (k + 1) * x) ^ 7 * Real.exp (-(polyaAShift (k + 1) * x)) ≤ 2 := by
    refine (Summable.tsum_le_tsum hz7_term hsum_z7 hmaj7).trans ?_
    rw [tsum_mul_left]
    have hfac7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    have he16_ub : Real.exp (-16) ≤ 1 / 8750000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 16) (by norm_num)]; linarith [exp_sixteen_ge_xi]
    rw [hfac7]
    calc 3 ^ 7 * 5040 * Real.exp (-16) * ∑' k : ℕ, Real.exp (-12) ^ k
        ≤ 3 ^ 7 * 5040 * (1 / 8750000) * (10 / 9) := by gcongr
      _ ≤ 2 := by norm_num
  -- Pointwise bounds on `m ≥ 3` (`k + 1`) terms: `x * |polyaRTerm j (k+1) u|`
  have hm3_pt : ∀ k : ℕ,
      polyaRTerm 0 (k + 1) u ≤ (1 / 8 : ℝ) * ((polyaAShift (k + 1) * x) ^ 7 * Real.exp (-(polyaAShift (k + 1) * x))) ∧
      x * |polyaRTerm 1 (k + 1) u| ≤ (1 / 8 : ℝ) * ((polyaAShift (k + 1) * x) ^ 7 * Real.exp (-(polyaAShift (k + 1) * x))) ∧
      x * polyaRTerm 2 (k + 1) u ≤ (3 / 8 : ℝ) * ((polyaAShift (k + 1) * x) ^ 7 * Real.exp (-(polyaAShift (k + 1) * x))) := fun k => by
    set m : ℝ := ((k + 3 : ℕ) : ℝ); set a := polyaAShift (k + 1); set z := a * x
    have ha_eq : a = m ^ 2 - 1 := by unfold a polyaAShift m; push_cast; ring
    have ha8 : 8 ≤ a := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hexp : a = (k : ℝ) ^ 2 + 6 * (k : ℝ) + 8 := by unfold a polyaAShift; push_cast; ring
      nlinarith only [hk, hexp]
    have hm2_le : m ^ 2 ≤ (9 / 8 : ℝ) * a := by linarith only [ha_eq, ha8]
    have hm4 : m ^ 4 ≤ 2 * a ^ 2 := by nlinarith only [hm2_le, ha8, sq_nonneg m]
    have hm2a : (3 / 2 : ℝ) * m ^ 2 * a ≤ 2 * a ^ 2 := by nlinarith only [hm2_le, ha8]
    have hz25 : 25 ≤ z := by dsimp only [z]; nlinarith only [ha8, hx]
    have ha2_le : a ^ 2 ≤ z ^ 2 / 9 := by
      have ha_le : a ≤ z / 3 := by dsimp only [z]; nlinarith only [ha8, hx]
      nlinarith only [ha8, ha_le, hz25]
    have hx_le_z8 : x ≤ z / 8 := by dsimp only [z]; nlinarith only [ha8, hx]
    have hEx : 0 < Real.exp (-z) := Real.exp_pos _
    have he0 : |polyaETerm 0 a u| = Real.exp (-z) := by
      simp only [polyaETerm, polyaEPoly]; change |(-1 : ℝ) ^ 0 * 1 * Real.exp (-z)| = Real.exp (-z)
      rw [pow_zero, one_mul, one_mul, abs_of_pos hEx]
    have he1 : |polyaETerm 1 a u| = (2 * z) * Real.exp (-z) := by
      simp only [polyaETerm, polyaEPoly]; change |(-1 : ℝ) ^ 1 * (2 * z) * Real.exp (-z)| = (2 * z) * Real.exp (-z)
      rw [pow_one, abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (by linarith only [hz25]), abs_of_pos hEx]
    have he2 : |polyaETerm 2 a u| ≤ (2 * z) ^ 2 * Real.exp (-z) := by
      simp only [polyaETerm, polyaEPoly]; change |(-1 : ℝ) ^ 2 * (4 * z ^ 2 - 4 * z) * Real.exp (-z)| ≤ (2 * z) ^ 2 * Real.exp (-z)
      rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, abs_mul, abs_of_pos (by nlinarith only [hz25]), abs_of_pos hEx]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hz25]) hEx.le
    have hm_eq : ((k + 1 + 2 : ℕ) : ℝ) = m := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [polyaRTerm]; rw [hm_eq]
      have h0e : polyaETerm 0 a u = Real.exp (-z) := by
        simp only [polyaETerm, polyaEPoly]; change (-1 : ℝ) ^ 0 * 1 * Real.exp (-z) = Real.exp (-z); ring
      rw [h0e]
      have hpoly : m ^ 4 + (3 / 2 : ℝ) * m ^ 2 * a * polyaQTerm 0 u ≤ (1 / 8 : ℝ) * z ^ 7 := by
        have h1 : m ^ 4 + (3 / 2 : ℝ) * m ^ 2 * a * polyaQTerm 0 u ≤ 4 * a ^ 2 := by
          have hq0_m : (3 / 2 : ℝ) * m ^ 2 * a * polyaQTerm 0 u ≤ (3 / 2 : ℝ) * m ^ 2 * a * 1 :=
            mul_le_mul_of_nonneg_left hq0_le (by positivity)
          linarith only [hm4, hm2a, hq0_m]
        have hz5 : 32 ≤ z ^ 5 := (by norm_num : (32 : ℝ) ≤ 25 ^ 5).trans (pow_le_pow_left₀ (by norm_num) hz25 5)
        have h2 : 4 * a ^ 2 ≤ (4 / 9 : ℝ) * z ^ 2 := by linarith only [ha2_le]
        have h3 : (4 / 9 : ℝ) * z ^ 2 ≤ (1 / 8 : ℝ) * z ^ 7 := by
          have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
          have hz7 : z ^ 7 = z ^ 2 * z ^ 5 := by ring
          rw [hz7]; nlinarith only [hz2, hz5]
        linarith only [h1, h2, h3]
      have hmul := mul_le_mul_of_nonneg_right hpoly hEx.le
      linarith only [hmul]
    · simp only [polyaRTerm]; rw [hm_eq]
      have habs1 : |m ^ 4 * polyaETerm 1 a u + (3 / 2 : ℝ) * m ^ 2 * a * (polyaQTerm 1 u * polyaETerm 0 a u + polyaQTerm 0 u * polyaETerm 1 a u)| ≤
          z ^ 6 * Real.exp (-z) := by
        have hs : |polyaQTerm 1 u * polyaETerm 0 a u + polyaQTerm 0 u * polyaETerm 1 a u| ≤ (3 + 2 * z) * Real.exp (-z) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, he0, he1, abs_of_pos hq0_pos]
          have h1 := mul_le_mul_of_nonneg_right hq1_abs hEx.le
          have h2 := mul_le_mul_of_nonneg_right hq0_le (mul_nonneg (by linarith only [hz25] : 0 ≤ 2 * z) hEx.le)
          linarith only [h1, h2]
        have htri : |m ^ 4 * polyaETerm 1 a u + (3 / 2 : ℝ) * m ^ 2 * a * (polyaQTerm 1 u * polyaETerm 0 a u + polyaQTerm 0 u * polyaETerm 1 a u)| ≤
            m ^ 4 * ((2 * z) * Real.exp (-z)) + ((3 / 2 : ℝ) * m ^ 2 * a) * ((3 + 2 * z) * Real.exp (-z)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (by positivity), he1]
          · rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hs (by positivity)
        have hpoly : 2 * a ^ 2 * (2 * z) + 2 * a ^ 2 * (3 + 2 * z) ≤ z ^ 6 := by
          have hz3 : 2 ≤ z ^ 3 := (by norm_num : (2 : ℝ) ≤ 25 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hz25 3)
          have h1 : 2 * a ^ 2 * (2 * z + (3 + 2 * z)) ≤ 2 * (z ^ 2 / 9) * (5 * z) :=
            mul_le_mul (by linarith only [ha2_le]) (by linarith only [hz25]) (by linarith only [hz25]) (by positivity)
          have hz6 : z ^ 6 = z ^ 3 * z ^ 3 := by ring
          have hz3nn : 0 ≤ z ^ 3 := pow_nonneg (by linarith only [hz25]) 3
          nlinarith only [h1, hz3, hz6, hz3nn]
        have h2a := mul_le_mul_of_nonneg_right hm4 (mul_nonneg (by linarith only [hz25] : 0 ≤ 2 * z) hEx.le)
        have h2b := mul_le_mul_of_nonneg_right hm2a (mul_nonneg (by linarith only [hz25] : 0 ≤ 3 + 2 * z) hEx.le)
        have hpe := mul_le_mul_of_nonneg_right hpoly hEx.le
        linarith only [htri, h2a, h2b, hpe]
      calc x * |m ^ 4 * polyaETerm 1 a u + (3 / 2 : ℝ) * m ^ 2 * a * (polyaQTerm 1 u * polyaETerm 0 a u + polyaQTerm 0 u * polyaETerm 1 a u)|
          ≤ (z / 8) * (z ^ 6 * Real.exp (-z)) := mul_le_mul hx_le_z8 habs1 (abs_nonneg _) (by positivity)
        _ = (1 / 8 : ℝ) * (z ^ 7 * Real.exp (-z)) := by ring
    · have habs2 : polyaRTerm 2 (k + 1) u ≤ 3 * (z ^ 6 * Real.exp (-z)) := by
        refine (le_abs_self _).trans ?_
        simp only [polyaRTerm]; rw [hm_eq]
        have hs : |polyaQTerm 2 u * polyaETerm 0 a u + 2 * polyaQTerm 1 u * polyaETerm 1 a u + polyaQTerm 0 u * polyaETerm 2 a u| ≤
            (14 + 12 * z + (2 * z) ^ 2) * Real.exp (-z) := by
          rw [add_mul, add_mul]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_of_pos hq2_pos, he0]; exact mul_le_mul_of_nonneg_right hq2_le hEx.le
          · rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, he1]
            calc 2 * (|polyaQTerm 1 u| * (2 * z * Real.exp (-z)))
                ≤ 2 * (3 * (2 * z * Real.exp (-z))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1_abs (by positivity)) (by norm_num)
              _ = 12 * z * Real.exp (-z) := by ring
          · rw [abs_mul, abs_of_pos hq0_pos]
            exact (mul_le_mul hq0_le he2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have htri : |m ^ 4 * polyaETerm 2 a u + (3 / 2 : ℝ) * m ^ 2 * a * (polyaQTerm 2 u * polyaETerm 0 a u + 2 * polyaQTerm 1 u * polyaETerm 1 a u + polyaQTerm 0 u * polyaETerm 2 a u)| ≤
            m ^ 4 * ((2 * z) ^ 2 * Real.exp (-z)) + ((3 / 2 : ℝ) * m ^ 2 * a) * ((14 + 12 * z + (2 * z) ^ 2) * Real.exp (-z)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left he2 (by positivity)
          · rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hs (by positivity)
        have hpoly : 2 * a ^ 2 * (2 * z) ^ 2 + 2 * a ^ 2 * (14 + 12 * z + (2 * z) ^ 2) ≤ 3 * z ^ 6 := by
          have hq : (2 * z) ^ 2 + (14 + 12 * z + (2 * z) ^ 2) ≤ 9 * z ^ 2 := by nlinarith only [hz25]
          have hz4nn : 0 ≤ z ^ 4 := pow_nonneg (by linarith only [hz25]) 4
          have hz4 : z ^ 4 ≤ z ^ 6 := by
            have h1 : 1 ≤ z ^ 2 := by nlinarith only [hz25]
            have h6 : z ^ 6 = z ^ 4 * z ^ 2 := by ring
            nlinarith only [h1, h6, hz4nn]
          have h1 : 2 * a ^ 2 * ((2 * z) ^ 2 + (14 + 12 * z + (2 * z) ^ 2)) ≤ 2 * (z ^ 2 / 9) * (9 * z ^ 2) :=
            mul_le_mul (by linarith only [ha2_le]) hq (by positivity) (by positivity)
          have h2 : 2 * a ^ 2 * (2 * z) ^ 2 + 2 * a ^ 2 * (14 + 12 * z + (2 * z) ^ 2) =
              2 * a ^ 2 * ((2 * z) ^ 2 + (14 + 12 * z + (2 * z) ^ 2)) := by ring
          have h3 : 2 * (z ^ 2 / 9) * (9 * z ^ 2) = 2 * z ^ 4 := by ring
          linarith only [h1, h2, h3, hz4, hz4nn]
        have h2a := mul_le_mul_of_nonneg_right hm4 (mul_nonneg (by positivity : 0 ≤ (2 * z) ^ 2) hEx.le)
        have h2b := mul_le_mul_of_nonneg_right hm2a (mul_nonneg (by positivity : 0 ≤ 14 + 12 * z + (2 * z) ^ 2) hEx.le)
        have hpe := mul_le_mul_of_nonneg_right hpoly hEx.le
        have hrew2 : 2 * a ^ 2 * ((2 * z) ^ 2 * Real.exp (-z)) + 2 * a ^ 2 * ((14 + 12 * z + (2 * z) ^ 2) * Real.exp (-z)) =
            (2 * a ^ 2 * (2 * z) ^ 2 + 2 * a ^ 2 * (14 + 12 * z + (2 * z) ^ 2)) * Real.exp (-z) := by ring
        have hrew3 : 3 * z ^ 6 * Real.exp (-z) = 3 * (z ^ 6 * Real.exp (-z)) := by ring
        linarith only [htri, h2a, h2b, hpe, hrew2, hrew3]
      calc x * polyaRTerm 2 (k + 1) u
          ≤ (z / 8) * (3 * (z ^ 6 * Real.exp (-z))) := mul_le_mul hx_le_z8 habs2 (hterm_signs (k + 1)).2 (by positivity)
        _ = (3 / 8 : ℝ) * (z ^ 7 * Real.exp (-z)) := by ring
  -- Now bound `k = 0` (`m = 2`, `a = 3`, `z0 = 3 * x ≥ 3 * 3.1415`)
  set z0 := 3 * x
  have ha0 : polyaAShift 0 = 3 := by unfold polyaAShift; norm_num
  have hz0_ge : 3 * 3.1415 ≤ z0 := by dsimp only [z0]; linarith only [hx]
  have hEx0 : 0 < Real.exp (-z0) := Real.exp_pos _
  have he0_0 : |polyaETerm 0 3 u| = Real.exp (-z0) := by
    simp only [polyaETerm, polyaEPoly]; change |(-1 : ℝ) ^ 0 * 1 * Real.exp (-z0)| = Real.exp (-z0)
    rw [pow_zero, one_mul, one_mul, abs_of_pos hEx0]
  have he1_0 : |polyaETerm 1 3 u| = (2 * z0) * Real.exp (-z0) := by
    simp only [polyaETerm, polyaEPoly]; change |(-1 : ℝ) ^ 1 * (2 * z0) * Real.exp (-z0)| = (2 * z0) * Real.exp (-z0)
    rw [pow_one, abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (by linarith only [hz0_ge]), abs_of_pos hEx0]
  have he2_0 : |polyaETerm 2 3 u| ≤ (2 * z0) ^ 2 * Real.exp (-z0) := by
    simp only [polyaETerm, polyaEPoly]; change |(-1 : ℝ) ^ 2 * (4 * z0 ^ 2 - 4 * z0) * Real.exp (-z0)| ≤ (2 * z0) ^ 2 * Real.exp (-z0)
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, abs_mul, abs_of_pos (by nlinarith only [hz0_ge]), abs_of_pos hEx0]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hz0_ge]) hEx0.le
  have hR0_le : polyaRSeries 0 u ≤ 1 := by
    unfold polyaRSeries; rw [(hsum 0).tsum_eq_zero_add]
    have ht0 : polyaRTerm 0 0 u ≤ 34 * Real.exp (-z0) := by
      simp only [polyaRTerm]; rw [ha0]
      have h0e : polyaETerm 0 3 u = Real.exp (-z0) := by
        simp only [polyaETerm, polyaEPoly]; change (-1 : ℝ) ^ 0 * 1 * Real.exp (-z0) = Real.exp (-z0); ring
      rw [h0e]; norm_num; nlinarith only [hq0_le, hEx0]
    have hez0 : Real.exp (-z0) ≤ 1 / 12000 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (exp_3pi_ge_xi.trans (Real.exp_le_exp.mpr hz0_ge))
    have ht_tail : ∑' k : ℕ, polyaRTerm 0 (k + 1) u ≤ 1 / 4 := by
      have h1 := Summable.tsum_le_tsum (fun k => (hm3_pt k).1)
        ((summable_nat_add_iff 1).mpr (hsum 0)) (hsum_z7.mul_left (1 / 8))
      rw [tsum_mul_left] at h1; linarith only [h1, htail_z7]
    linarith only [ht0, hez0, ht_tail]
  have hxR1_le : x * |polyaRSeries 1 u| ≤ 3 := by
    unfold polyaRSeries; rw [(hsum 1).tsum_eq_zero_add]
    have ht0 : |polyaRTerm 1 0 u| ≤ z0 ^ 3 * Real.exp (-z0) := by
      simp only [polyaRTerm]; rw [ha0]
      have hs : |polyaQTerm 1 u * polyaETerm 0 3 u + polyaQTerm 0 u * polyaETerm 1 3 u| ≤ (3 + 2 * z0) * Real.exp (-z0) := by
        rw [add_mul]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, he0_0]; exact mul_le_mul_of_nonneg_right hq1_abs hEx0.le
        · rw [abs_mul, abs_of_pos hq0_pos, he1_0]
          exact (mul_le_mul_of_nonneg_right hq0_le (by positivity)).trans_eq (one_mul _)
      have h1 : |((0 + 2 : ℕ) : ℝ) ^ 4 * polyaETerm 1 3 u + (3 / 2 : ℝ) * ((0 + 2 : ℕ) : ℝ) ^ 2 * 3 *
          (polyaQTerm 1 u * polyaETerm 0 3 u + polyaQTerm 0 u * polyaETerm 1 3 u)| ≤
          16 * ((2 * z0) * Real.exp (-z0)) + 18 * ((3 + 2 * z0) * Real.exp (-z0)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (by positivity), he1_0]; norm_num
        · rw [abs_mul, abs_of_pos (by positivity)]; norm_num; exact hs
      have hpoly : 16 * (2 * z0) + 18 * (3 + 2 * z0) ≤ z0 ^ 3 := by
        have h9 : (9 : ℝ) ≤ z0 := by linarith only [hz0_ge]
        have h81 : 81 ≤ z0 ^ 2 := by nlinarith only [h9]
        have h3 : z0 ^ 3 = z0 * z0 ^ 2 := by ring
        nlinarith only [h9, h81, h3]
      have hmul := mul_le_mul_of_nonneg_right hpoly hEx0.le
      have hrew : 16 * ((2 * z0) * Real.exp (-z0)) + 18 * ((3 + 2 * z0) * Real.exp (-z0)) =
          (16 * (2 * z0) + 18 * (3 + 2 * z0)) * Real.exp (-z0) := by ring
      linarith only [h1, hmul, hrew]
    have hxt0 : x * |polyaRTerm 1 0 u| ≤ 1 := by
      have h1 : x * |polyaRTerm 1 0 u| ≤ (1 / 3 : ℝ) * (z0 ^ 4 * Real.exp (-z0)) := by
        have hm := mul_le_mul_of_nonneg_left ht0 hx_pos.le
        have heq : x * (z0 ^ 3 * Real.exp (-z0)) = (1 / 3 : ℝ) * (z0 ^ 4 * Real.exp (-z0)) := by dsimp only [z0]; ring
        linarith only [hm, heq]
      have h2 := pow_mul_exp_neg_antitone_xi 4 (by norm_num) hz0_ge
      have h3 : (3 * 3.1415 : ℝ) ^ 4 * Real.exp (-(3 * 3.1415)) ≤ 3 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        calc (3 * 3.1415 : ℝ) ^ 4 ≤ 3 * 12000 := by norm_num
          _ ≤ 3 * Real.exp (3 * 3.1415) := mul_le_mul_of_nonneg_left exp_3pi_ge_xi (by norm_num)
      linarith only [h1, h2, h3]
    have hxt_tail : x * |∑' k : ℕ, polyaRTerm 1 (k + 1) u| ≤ 1 / 4 := by
      have h1 : x * |∑' k : ℕ, polyaRTerm 1 (k + 1) u| ≤ x * ∑' k : ℕ, |polyaRTerm 1 (k + 1) u| := by
        rw [← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr (hsum 1)).norm) hx_pos.le
      have h2 := Summable.tsum_le_tsum (fun k => (hm3_pt k).2.1)
        (((summable_nat_add_iff 1).mpr (hsum 1)).norm.mul_left x) (hsum_z7.mul_left (1 / 8))
      rw [tsum_mul_left, tsum_mul_left] at h2
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left htail_z7 (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans (by norm_num)))
    have htri := mul_le_mul_of_nonneg_left (abs_add_le (polyaRTerm 1 0 u) (∑' k : ℕ, polyaRTerm 1 (k + 1) u)) hx_pos.le
    have hdist : x * (|polyaRTerm 1 0 u| + |∑' k : ℕ, polyaRTerm 1 (k + 1) u|) =
        x * |polyaRTerm 1 0 u| + x * |∑' k : ℕ, polyaRTerm 1 (k + 1) u| := by ring
    linarith only [htri, hdist, hxt0, hxt_tail]
  have hxR2_le : x * polyaRSeries 2 u ≤ 6 := by
    unfold polyaRSeries; rw [(hsum 2).tsum_eq_zero_add, mul_add]
    have ht0 : polyaRTerm 2 0 u ≤ 2 * z0 ^ 4 * Real.exp (-z0) := by
      refine (le_abs_self _).trans ?_
      simp only [polyaRTerm]; rw [ha0]
      have hs : |polyaQTerm 2 u * polyaETerm 0 3 u + 2 * polyaQTerm 1 u * polyaETerm 1 3 u + polyaQTerm 0 u * polyaETerm 2 3 u| ≤
          (14 + 12 * z0 + (2 * z0) ^ 2) * Real.exp (-z0) := by
        rw [add_mul, add_mul]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul, abs_of_pos hq2_pos, he0_0]; exact mul_le_mul_of_nonneg_right hq2_le hEx0.le
        · rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, he1_0]
          calc 2 * (|polyaQTerm 1 u| * (2 * z0 * Real.exp (-z0)))
              ≤ 2 * (3 * (2 * z0 * Real.exp (-z0))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1_abs (by positivity)) (by norm_num)
            _ = 12 * z0 * Real.exp (-z0) := by ring
        · rw [abs_mul, abs_of_pos hq0_pos]
          exact (mul_le_mul hq0_le he2_0 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h1 : |((0 + 2 : ℕ) : ℝ) ^ 4 * polyaETerm 2 3 u + (3 / 2 : ℝ) * ((0 + 2 : ℕ) : ℝ) ^ 2 * 3 *
          (polyaQTerm 2 u * polyaETerm 0 3 u + 2 * polyaQTerm 1 u * polyaETerm 1 3 u + polyaQTerm 0 u * polyaETerm 2 3 u)| ≤
          16 * ((2 * z0) ^ 2 * Real.exp (-z0)) + 18 * ((14 + 12 * z0 + (2 * z0) ^ 2) * Real.exp (-z0)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (by positivity)]; norm_num; exact he2_0
        · rw [abs_mul, abs_of_pos (by positivity)]; norm_num; exact hs
      have hpoly : 16 * (2 * z0) ^ 2 + 18 * (14 + 12 * z0 + (2 * z0) ^ 2) ≤ 2 * z0 ^ 4 := by
        set t := z0 - 94 / 10; have ht : 0 ≤ t := by dsimp only [t]; linarith only [hz0_ge]
        have hdiff : 2 * z0 ^ 4 - (16 * (2 * z0) ^ 2 + 18 * (14 + 12 * z0 + (2 * z0) ^ 2)) =
            2 * t ^ 4 + (376 / 5 : ℝ) * t ^ 3 + (23108 / 25 : ℝ) * t ^ 2 + (483984 / 125 : ℝ) * t + (822262 / 625 : ℝ) := by dsimp only [t]; ring
        have hnn : 0 ≤ 2 * t ^ 4 + (376 / 5 : ℝ) * t ^ 3 + (23108 / 25 : ℝ) * t ^ 2 + (483984 / 125 : ℝ) * t + (822262 / 625 : ℝ) := by positivity
        linarith only [hdiff, hnn]
      have hmul := mul_le_mul_of_nonneg_right hpoly hEx0.le
      have hrew : 16 * ((2 * z0) ^ 2 * Real.exp (-z0)) + 18 * ((14 + 12 * z0 + (2 * z0) ^ 2) * Real.exp (-z0)) =
          (16 * (2 * z0) ^ 2 + 18 * (14 + 12 * z0 + (2 * z0) ^ 2)) * Real.exp (-z0) := by ring
      linarith only [h1, hmul, hrew]
    have hxt0 : x * polyaRTerm 2 0 u ≤ 5 := by
      have h1 : x * polyaRTerm 2 0 u ≤ (2 / 3 : ℝ) * (z0 ^ 5 * Real.exp (-z0)) := by
        have hm := mul_le_mul_of_nonneg_left ht0 hx_pos.le
        have heq : x * (2 * z0 ^ 4 * Real.exp (-z0)) = (2 / 3 : ℝ) * (z0 ^ 5 * Real.exp (-z0)) := by dsimp only [z0]; ring
        linarith only [hm, heq]
      have h2 := pow_mul_exp_neg_antitone_xi 5 (by norm_num) hz0_ge
      have h3 : (3 * 3.1415 : ℝ) ^ 5 * Real.exp (-(3 * 3.1415)) ≤ 15 / 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        calc (3 * 3.1415 : ℝ) ^ 5 ≤ (15 / 2 : ℝ) * 12000 := by norm_num
          _ ≤ (15 / 2 : ℝ) * Real.exp (3 * 3.1415) := mul_le_mul_of_nonneg_left exp_3pi_ge_xi (by norm_num)
      linarith only [h1, h2, h3]
    have hxt_tail : x * ∑' k : ℕ, polyaRTerm 2 (k + 1) u ≤ 3 / 4 := by
      have h1 := Summable.tsum_le_tsum (fun k => (hm3_pt k).2.2)
        (((summable_nat_add_iff 1).mpr (hsum 2)).mul_left x) (hsum_z7.mul_left (3 / 8))
      rw [tsum_mul_left, tsum_mul_left] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left htail_z7 (by norm_num : (0 : ℝ) ≤ 3 / 8)).trans (by norm_num))
    linarith only [hxt0, hxt_tail]
  exact ⟨hR0_pos, hR0_le, hR1_np, hR2_nn, hxR1_le, hxR2_le⟩

/-- **Pointwise Two-Sided Log-Derivative Sandwich for Riemann `ξ(s)` on `[0, ∞)`:**
    For ALL `u ≥ 0`, with `L(u) = log(polyaKernelPhi u)`:
    1. `4 π e^{2u} ≤ -L''(u)`;
    2. `-L'(u) ≤ 2 π e^{2u} - 9/2`;
    3. `-u^2 L''(u) ≤ 2 (-u^2 L'(u)) + 9 u^2 + 1`;
    4. `L'(u) ≤ 0`, `|L'(u)| ≤ 8 e^{2u}`, and `|L''(u)| ≤ 35 e^{2u}`. -/
theorem xi_logDeriv2_sandwich {u : ℝ} (hu : 0 ≤ u) :
    let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
    4 * Real.pi * Real.exp (2 * u) ≤ -iteratedDeriv 2 L u ∧
    -deriv L u ≤ 2 * Real.pi * Real.exp (2 * u) - 9 / 2 ∧
    -u ^ 2 * iteratedDeriv 2 L u ≤ 2 * (-u ^ 2 * deriv L u) + 9 * u ^ 2 + 1 ∧
    deriv L u ≤ 0 ∧
    |deriv L u| ≤ 8 * Real.exp (2 * u) ∧
    |iteratedDeriv 2 L u| ≤ 35 * Real.exp (2 * u) := by
  dsimp only
  have hu' : -(1 / 10 : ℝ) < u := by linarith
  have ⟨hL1_eq, hL2_eq⟩ := xi_log_deriv12_formulas hu'
  have ⟨hx_gt, hy_gt⟩ := polyaXVar_ge_pi_d4 hu
  have ⟨hR0_pos, hR0_le, hR1_np, hR2_nn, hxR1_le, hxR2_le⟩ := xi_rSeries_weighted_bounds hu
  set x := polyaXVar u; set y := polyaYVar u
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hy_lt_x : y < x := by dsimp only [y, polyaYVar]; linarith
  have h1R_ge : 1 ≤ 1 + polyaRSeries 0 u := by linarith
  have h1R_pos : 0 < 1 + polyaRSeries 0 u := by linarith
  have hx_def : x = Real.pi * Real.exp (2 * u) := rfl
  -- (1) Lower bound `4 x ≤ -L''(u)` from `R'' / (1 + R) ≤ 6/x < 6x / y^2`
  have hR2_le_6x : polyaRSeries 2 u ≤ 6 / x := (le_div_iff₀ hx_pos).mpr (by linarith)
  have h6x_le : 6 / x ≤ 6 * x / y ^ 2 := by
    rw [div_le_div_iff₀ hx_pos (sq_pos_of_pos hy_pos)]; nlinarith
  have hlow : 4 * Real.pi * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (polyaKernelPhi t)) u := by
    rw [show 4 * Real.pi * Real.exp (2 * u) = 4 * x by rw [hx_def]; ring, hL2_eq]
    have h1 : (polyaRSeries 2 u * (1 + polyaRSeries 0 u) - polyaRSeries 1 u ^ 2) / (1 + polyaRSeries 0 u) ^ 2 ≤
        polyaRSeries 2 u := by
      have hnum : polyaRSeries 2 u * (1 + polyaRSeries 0 u) - polyaRSeries 1 u ^ 2 ≤
          polyaRSeries 2 u * (1 + polyaRSeries 0 u) := by linarith [sq_nonneg (polyaRSeries 1 u)]
      calc _ ≤ (polyaRSeries 2 u * (1 + polyaRSeries 0 u)) / (1 + polyaRSeries 0 u) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = polyaRSeries 2 u / (1 + polyaRSeries 0 u) := by field_simp [h1R_pos.ne']
        _ ≤ polyaRSeries 2 u := div_le_self hR2_nn h1R_ge
    have hneg6 : -6 * x / y ^ 2 = -(6 * x / y ^ 2) := by ring
    linarith only [h1, hR2_le_6x, h6x_le, hneg6]
  -- (2) First derivative bound `-L'(u) ≤ 2 x - 9/2` from `-R' / (1 + R) ≤ 3/x < 3/y`
  have hnegR1_le : -polyaRSeries 1 u ≤ 3 / x := by
    rw [← abs_of_nonpos hR1_np]; exact (le_div_iff₀ hx_pos).mpr (by linarith only [hxR1_le])
  have h3x_le_3y : 3 / x ≤ 3 / y := div_le_div_of_nonneg_left (by norm_num) hy_pos hy_lt_x.le
  have hL1_ub : -deriv (fun t => Real.log (polyaKernelPhi t)) u ≤ 2 * Real.pi * Real.exp (2 * u) - 9 / 2 := by
    rw [show 2 * Real.pi * Real.exp (2 * u) = 2 * x by rw [hx_def]; ring, hL1_eq]
    have hdiv : -(polyaRSeries 1 u / (1 + polyaRSeries 0 u)) ≤ 3 / y := by
      rw [← neg_div]
      exact (div_le_self (by linarith only [hR1_np]) h1R_ge).trans (hnegR1_le.trans h3x_le_3y)
    linarith only [hdiv]
  -- (3) Weighted Cramér–Rao bound `-u^2 L''(u) ≤ 2 (-u^2 L'(u)) + 9 u^2 + 1`
  have hu2_rem : u ^ 2 * (6 / y + 6 * x / y ^ 2) ≤ 1 := by
    have hrew : 6 / y + 6 * x / y ^ 2 = 12 / y + 9 / y ^ 2 := by
      have hxy : x = y + 3 / 2 := by dsimp only [y, polyaYVar]; ring
      rw [hxy]; field_simp [hy_pos.ne']; ring
    rw [hrew]
    rcases le_or_gt u (1 / 4) with hu14 | hu14
    · have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith only [hu, hu14]
      have h1 : 12 / y ≤ 12 / (1.6415 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy_gt.le
      have h2 : 9 / y ^ 2 ≤ 9 / (1.6415 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hy_gt.le 2)
      nlinarith only [hu2, h1, h2, sq_nonneg u]
    · have he12 : (164 / 100 : ℝ) ≤ Real.exp (1 / 2) := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
        norm_num at hs; linarith
      have hx_ge5 : (515 / 100 : ℝ) ≤ x := by
        have h1 : Real.exp (1 / 2) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith only [hu14])
        rw [hx_def]; nlinarith only [he12, h1, Real.pi_gt_d4]
      have hy_ge710 : (7 / 10 : ℝ) * x ≤ y := by dsimp only [y, polyaYVar]; linarith only [hx_ge5]
      have h12 : 12 / y ≤ 12 / ((7 / 10 : ℝ) * x) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hy_ge710
      have h9 : 9 / y ^ 2 ≤ 9 / ((7 / 10 : ℝ) * x) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hy_ge710 2)
      have h9x : 9 / ((7 / 10 : ℝ) * x) ^ 2 ≤ 4 / x := by
        rw [div_le_div_iff₀ (by positivity) hx_pos]; nlinarith only [hx_ge5]
      have h21 : 12 / y + 9 / y ^ 2 ≤ 22 / x := by
        have h12' : 12 / ((7 / 10 : ℝ) * x) = (120 / 7 : ℝ) / x := by field_simp [hx_pos.ne']; ring
        have h18 : (120 / 7 : ℝ) / x ≤ 18 / x := div_le_div_of_nonneg_right (by norm_num) hx_pos.le
        have hsum : (18 : ℝ) / x + 4 / x = 22 / x := by ring
        linarith only [h12, h12', h18, h9, h9x, hsum]
      have hu2_exp : u ^ 2 ≤ Real.exp (2 * u) / (738 / 100 : ℝ) := by
        have he_u : Real.exp 1 * u ≤ Real.exp u := by
          have h := Real.add_one_le_exp (u - 1)
          have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
          rw [← Real.exp_add, show (1 : ℝ) + (u - 1) = u by ring] at hm; linarith only [hm]
        have hsq : Real.exp 2 * u ^ 2 ≤ Real.exp (2 * u) := by
          have h2 := pow_le_pow_left₀ (by positivity) he_u 2
          rw [mul_pow, show Real.exp 1 ^ 2 = Real.exp 2 by rw [sq, ← Real.exp_add]; norm_num,
            show Real.exp u ^ 2 = Real.exp (2 * u) by rw [sq, ← Real.exp_add, two_mul]] at h2
          exact h2
        rw [le_div_iff₀ (by norm_num)]; nlinarith only [hsq, exp_two_ge_xi, sq_nonneg u]
      have hcomb : u ^ 2 * (22 / x) ≤ 1 := by
        rw [hx_def]
        calc u ^ 2 * (22 / (Real.pi * Real.exp (2 * u)))
            ≤ (Real.exp (2 * u) / (738 / 100 : ℝ)) * (22 / (Real.pi * Real.exp (2 * u))) :=
              mul_le_mul_of_nonneg_right hu2_exp (by positivity)
          _ = 22 / ((738 / 100 : ℝ) * Real.pi) := by field_simp [(Real.exp_pos (2 * u)).ne', Real.pi_pos.ne']
          _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [Real.pi_gt_d4]
      exact (mul_le_mul_of_nonneg_left h21 (sq_nonneg u)).trans hcomb
  have hcr_pt : -u ^ 2 * iteratedDeriv 2 (fun t => Real.log (polyaKernelPhi t)) u ≤
      2 * (-u ^ 2 * deriv (fun t => Real.log (polyaKernelPhi t)) u) + 9 * u ^ 2 + 1 := by
    have hdiff : -iteratedDeriv 2 (fun t => Real.log (polyaKernelPhi t)) u -
        2 * (-deriv (fun t => Real.log (polyaKernelPhi t)) u) - 9 =
        (6 / y + 6 * x / y ^ 2) - polyaRSeries 2 u / (1 + polyaRSeries 0 u) +
        (polyaRSeries 1 u / (1 + polyaRSeries 0 u)) * (2 + polyaRSeries 1 u / (1 + polyaRSeries 0 u)) := by
      rw [hL1_eq, hL2_eq]; field_simp [h1R_pos.ne', hy_pos.ne']; ring
    have hqR1_le : -polyaRSeries 1 u / (1 + polyaRSeries 0 u) ≤ 1 := by
      exact (div_le_self (by linarith) h1R_ge).trans (hnegR1_le.trans (by rw [div_le_one hx_pos]; linarith))
    have hR1_term_np : (polyaRSeries 1 u / (1 + polyaRSeries 0 u)) * (2 + polyaRSeries 1 u / (1 + polyaRSeries 0 u)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hR1_np h1R_pos.le) (by linarith [show -(polyaRSeries 1 u / (1 + polyaRSeries 0 u)) = -polyaRSeries 1 u / (1 + polyaRSeries 0 u) by ring])
    have hR2_term_nn : 0 ≤ polyaRSeries 2 u / (1 + polyaRSeries 0 u) := div_nonneg hR2_nn h1R_pos.le
    have hpt : -iteratedDeriv 2 (fun t => Real.log (polyaKernelPhi t)) u -
        2 * (-deriv (fun t => Real.log (polyaKernelPhi t)) u) - 9 ≤ 6 / y + 6 * x / y ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hpt (sq_nonneg u)
    linarith
  -- (4) `L'(u) ≤ 0` via monotonicity of `L'` (`L'' ≤ 0` and `L'(0) = 0`)
  have hL1_np : deriv (fun t => Real.log (polyaKernelPhi t)) u ≤ 0 := by
    have hanti : AntitoneOn (deriv (fun t => Real.log (polyaKernelPhi t))) (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (continuousOn_of_forall_continuousAt fun s hs =>
          (hasDerivAt_log_polyaKernelPhi_chain (by linarith [Set.mem_Ici.mp hs])).1.continuousAt)
        (fun s hs =>
          (hasDerivAt_log_polyaKernelPhi_chain (by linarith [show (0 : ℝ) < s by simpa [interior_Ici] using hs])).1.differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
          rw [(hasDerivAt_log_polyaKernelPhi_chain (by linarith)).1.deriv]
          have h2 := xi_log_deriv12_formulas (by linarith : -(1 / 10 : ℝ) < s)
          have hsb := xi_rSeries_weighted_bounds hs0
          have ⟨hxs, hys⟩ := polyaXVar_ge_pi_d4 hs0
          have h1s : 1 ≤ 1 + polyaRSeries 0 s := by linarith [hsb.1]
          have h1s_p : 0 < 1 + polyaRSeries 0 s := by linarith
          have hR2s : polyaRSeries 2 s ≤ 6 / polyaXVar s := (le_div_iff₀ (by linarith)).mpr (by linarith [hsb.2.2.2.2.2])
          have h6s : 6 / polyaXVar s ≤ 6 * polyaXVar s / polyaYVar s ^ 2 := by
            rw [div_le_div_iff₀ (by linarith) (sq_pos_of_pos (by linarith))]
            have : polyaYVar s < polyaXVar s := by unfold polyaYVar; linarith
            nlinarith
          have hdiv_s : (polyaRSeries 2 s * (1 + polyaRSeries 0 s) - polyaRSeries 1 s ^ 2) / (1 + polyaRSeries 0 s) ^ 2 ≤
              polyaRSeries 2 s := by
            have hnum : polyaRSeries 2 s * (1 + polyaRSeries 0 s) - polyaRSeries 1 s ^ 2 ≤
                polyaRSeries 2 s * (1 + polyaRSeries 0 s) := by linarith [sq_nonneg (polyaRSeries 1 s)]
            calc _ ≤ (polyaRSeries 2 s * (1 + polyaRSeries 0 s)) / (1 + polyaRSeries 0 s) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg _)
              _ = polyaRSeries 2 s / (1 + polyaRSeries 0 s) := by field_simp [h1s_p.ne']
              _ ≤ polyaRSeries 2 s := div_le_self hsb.2.2.2.1 h1s
          have hneg6s : -6 * polyaXVar s / polyaYVar s ^ 2 = -(6 * polyaXVar s / polyaYVar s ^ 2) := by ring
          rw [h2.2]; linarith only [hxs, hR2s, h6s, hdiv_s, hneg6s]
    exact (hanti (le_refl (0 : ℝ)) hu hu).trans_eq polyaKernelPhi_pos_even_and_zero_derivs.2.2.2.2.1
  -- (5) Coarse absolute bounds `|L'(u)| ≤ 8 e^{2u}` and `|L''(u)| ≤ 35 e^{2u}`
  have hL1_abs : |deriv (fun t => Real.log (polyaKernelPhi t)) u| ≤ 8 * Real.exp (2 * u) := by
    rw [abs_of_nonpos hL1_np]; nlinarith [Real.pi_lt_four, Real.exp_pos (2 * u)]
  have hL2_abs : |iteratedDeriv 2 (fun t => Real.log (polyaKernelPhi t)) u| ≤ 35 * Real.exp (2 * u) := by
    have hL2_np : iteratedDeriv 2 (fun t => Real.log (polyaKernelPhi t)) u ≤ 0 := by
      have : 0 < 4 * Real.pi * Real.exp (2 * u) := mul_pos (by positivity) (Real.exp_pos _)
      linarith only [hlow, this]
    rw [abs_of_nonpos hL2_np, hL2_eq]
    have h6y : 6 * x / y ^ 2 ≤ 4 * x := by
      rw [div_le_iff₀ (sq_pos_of_pos hy_pos)]
      have hy2 : (3 / 2 : ℝ) ≤ y ^ 2 := by nlinarith only [hy_gt]
      nlinarith only [hx_pos, hy2]
    have hneg_R1_sq : -(polyaRSeries 2 u * (1 + polyaRSeries 0 u) - polyaRSeries 1 u ^ 2) / (1 + polyaRSeries 0 u) ^ 2 ≤ 1 := by
      have h1 : -polyaRSeries 1 u ≤ 1 := hnegR1_le.trans (by rw [div_le_one hx_pos]; linarith only [hx_gt])
      have hsq : polyaRSeries 1 u ^ 2 ≤ 1 := by nlinarith only [h1, hR1_np]
      have hmul : 0 ≤ polyaRSeries 2 u * (1 + polyaRSeries 0 u) := mul_nonneg hR2_nn h1R_pos.le
      have hnum : -(polyaRSeries 2 u * (1 + polyaRSeries 0 u) - polyaRSeries 1 u ^ 2) ≤ 1 := by linarith only [hsq, hmul]
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans (div_le_self zero_le_one (one_le_pow₀ h1R_ge))
    have he1 : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith only [hu])
    have hx_le : x ≤ 4 * Real.exp (2 * u) := by rw [hx_def]; nlinarith only [Real.pi_lt_four, Real.exp_pos (2 * u)]
    have hrew : -(-6 * x / y ^ 2 - 4 * x + (polyaRSeries 2 u * (1 + polyaRSeries 0 u) - polyaRSeries 1 u ^ 2) / (1 + polyaRSeries 0 u) ^ 2) =
        6 * x / y ^ 2 + 4 * x + -(polyaRSeries 2 u * (1 + polyaRSeries 0 u) - polyaRSeries 1 u ^ 2) / (1 + polyaRSeries 0 u) ^ 2 := by ring
    rw [hrew]; linarith only [h6y, hneg_R1_sq, he1, hx_le]
  exact ⟨hlow, hL1_ub, hcr_pt, hL1_np, hL1_abs, hL2_abs⟩

-- ============================================================================
-- SECTION 2: SHARPENED RIEMANN `ξ(s)` BRASCAMP–LIEB ENVELOPE `g_M''(y) ≤ 2/M + 1/(12√M)`
-- ============================================================================

private theorem hasDerivAt_real_sqrt_xi {y : ℝ} (hy : 0 < y) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ => (Real.sqrt (y + t) + Real.sqrt y)⁻¹) (𝓝[≠] 0) (𝓝 (1 / (2 * Real.sqrt y))) := by
    have hcont : ContinuousAt (fun t : ℝ => (Real.sqrt (y + t) + Real.sqrt y)⁻¹) 0 :=
      ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add continuous_const).continuousAt.inv₀
        (by simp; linarith)
    have hval : (Real.sqrt (y + 0) + Real.sqrt y)⁻¹ = 1 / (2 * Real.sqrt y) := by
      rw [add_zero, one_div]; congr 1; ring
    exact hval ▸ (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (show -(y / 2) < 0 by linarith)),
    self_mem_nhdsWithin] with t ht hne
  have hyt : 0 < y + t := by linarith [Set.mem_Ioi.mp ht]
  have hden : 0 < Real.sqrt (y + t) + Real.sqrt y := add_pos (Real.sqrt_pos.mpr hyt) hs_pos
  have hdiff : (Real.sqrt (y + t) - Real.sqrt y) * (Real.sqrt (y + t) + Real.sqrt y) = t := by
    have h1 := Real.sq_sqrt hyt.le; have h2 := Real.sq_sqrt hy.le; nlinarith
  rw [smul_eq_mul, inv_eq_one_div]
  have hne0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
  field_simp [hne0, hden.ne']; linarith

/-- Sharpened Riemann `ξ(s)` Brascamp–Lieb envelope `g_M^ξ(y) = y^2 / (M + 4 π y e^{2√y})` (`M = 2n`). -/
noncomputable def xiBLFunction (M y : ℝ) : ℝ :=
  y ^ 2 / (M + 4 * Real.pi * y * Real.exp (2 * Real.sqrt y))

/-- Exact 1st derivative of `xiBLFunction M`. -/
noncomputable def xiBLFunctionDeriv (M y : ℝ) : ℝ :=
  let s := Real.sqrt y
  let X := 4 * Real.pi * y * Real.exp (2 * s)
  y * (2 * M + (1 - s) * X) / (M + X) ^ 2

/-- Exact 2nd derivative of `xiBLFunction M`. -/
noncomputable def xiBLFunctionDeriv2 (M y : ℝ) : ℝ :=
  let s := Real.sqrt y
  let X := 4 * Real.pi * y * Real.exp (2 * s)
  (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3

/-- Exact 1st and 2nd derivatives of `xiBLFunction M` on `y > 0` with sharpened uniform upper
    curvature bound `g_M''(y) ≤ 2 / M + 1 / (12 √M)` (using `5^2 s^4 ≤ 8π s^4 ≤ X` and `6 M X^5 ≤ (M+X)^6`). -/
theorem xiBLFunction_deriv2_le {M y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    HasDerivAt (xiBLFunction M) (xiBLFunctionDeriv M y) y ∧
    HasDerivAt (xiBLFunctionDeriv M) (xiBLFunctionDeriv2 M y) y ∧
    xiBLFunctionDeriv2 M y ≤ 2 / M + 1 / (12 * Real.sqrt M) := by
  set s := Real.sqrt y
  set e := Real.exp (2 * s)
  set X := 4 * Real.pi * y * e
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy
  have hs2 : s ^ 2 = y := Real.sq_sqrt hy.le
  have he_pos : 0 < e := Real.exp_pos _
  have hX_pos : 0 < X := by positivity
  have hD_pos : 0 < M + X := by linarith
  have hds : HasDerivAt Real.sqrt (1 / (2 * s)) y := hasDerivAt_real_sqrt_xi hy
  have hde : HasDerivAt (fun t => Real.exp (2 * Real.sqrt t)) (e / s) y := by
    refine ((hds.const_mul 2).exp).congr_deriv ?_
    change Real.exp (2 * s) * (2 * (1 / (2 * s))) = e / s
    dsimp only [e]; field_simp [hs_pos.ne']
  have hdX : HasDerivAt (fun t => 4 * Real.pi * t * Real.exp (2 * Real.sqrt t)) (X * (1 + s) / y) y := by
    have h1 : HasDerivAt (fun t => 4 * Real.pi * t) (4 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (4 * Real.pi)
    refine (h1.mul hde).congr_deriv ?_
    change 4 * Real.pi * e + 4 * Real.pi * y * (e / s) = X * (1 + s) / y
    dsimp only [X]; field_simp [hs_pos.ne', hy.ne']; rw [← hs2]; ring
  have hdD : HasDerivAt (fun t => M + 4 * Real.pi * t * Real.exp (2 * Real.sqrt t)) (X * (1 + s) / y) y := by
    simpa using hdX.const_add M
  have hd1 : HasDerivAt (xiBLFunction M) (xiBLFunctionDeriv M y) y := by
    unfold xiBLFunction xiBLFunctionDeriv
    refine ((hasDerivAt_pow 2 y).div hdD hD_pos.ne').congr_deriv ?_
    change ((2 : ℝ) * y ^ 1 * (M + X) - y ^ 2 * (X * (1 + s) / y)) / (M + X) ^ 2 =
      y * (2 * M + (1 - s) * X) / (M + X) ^ 2
    field_simp [hD_pos.ne', hy.ne']; ring
  have hd2 : HasDerivAt (xiBLFunctionDeriv M) (xiBLFunctionDeriv2 M y) y := by
    unfold xiBLFunctionDeriv xiBLFunctionDeriv2
    have hd_num : HasDerivAt (fun t => t * (2 * M + (1 - Real.sqrt t) * (4 * Real.pi * t * Real.exp (2 * Real.sqrt t))))
        (2 * M + (2 - (3 / 2 : ℝ) * s - s ^ 2) * X) y := by
      have h1ms : HasDerivAt (fun t => 1 - Real.sqrt t) (-(1 / (2 * s))) y := by
        simpa using hds.const_sub 1
      have hterm : HasDerivAt (fun t => 2 * M + (1 - Real.sqrt t) * (4 * Real.pi * t * Real.exp (2 * Real.sqrt t)))
          (-(1 / (2 * s)) * X + (1 - s) * (X * (1 + s) / y)) y := by
        simpa [X, e, s] using (h1ms.mul hdX).const_add (2 * M)
      refine ((hasDerivAt_id y).mul hterm).congr_deriv ?_
      change 1 * (2 * M + (1 - s) * X) + y * (-(1 / (2 * s)) * X + (1 - s) * (X * (1 + s) / y)) =
        2 * M + (2 - (3 / 2 : ℝ) * s - s ^ 2) * X
      field_simp [hs_pos.ne', hy.ne']; rw [← hs2]; ring
    have hd_den : HasDerivAt (fun t => (M + 4 * Real.pi * t * Real.exp (2 * Real.sqrt t)) ^ 2)
        (2 * (M + X) * (X * (1 + s) / y)) y := by
      refine (hdD.pow 2).congr_deriv ?_
      change (2 : ℝ) * (M + X) ^ 1 * (X * (1 + s) / y) = _; ring
    refine (hd_num.div hd_den (sq_pos_of_pos hD_pos).ne').congr_deriv ?_
    change ((2 * M + (2 - (3 / 2 : ℝ) * s - s ^ 2) * X) * (M + X) ^ 2 -
        (y * (2 * M + (1 - s) * X)) * (2 * (M + X) * (X * (1 + s) / y))) / ((M + X) ^ 2) ^ 2 =
      (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3
    field_simp [hD_pos.ne', hy.ne']; ring
  have hbd : xiBLFunctionDeriv2 M y ≤ 2 / M + 1 / (12 * Real.sqrt M) := by
    unfold xiBLFunctionDeriv2; dsimp only
    change (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3 ≤ _
    have hnum_le : 2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2 ≤
        2 * M ^ 2 + s ^ 2 * X ^ 2 := by
      have h1 : 0 ≤ (s ^ 2 + (11 / 2 : ℝ) * s) * M * X := by positivity
      have h2 : 0 ≤ (3 / 2 : ℝ) * s * X ^ 2 := by positivity
      linarith
    have hterm1 : 2 * M ^ 2 / (M + X) ^ 3 ≤ 2 / M := by
      have hle : M ^ 3 ≤ (M + X) ^ 3 := pow_le_pow_left₀ hM.le (by linarith) 3
      calc 2 * M ^ 2 / (M + X) ^ 3 ≤ 2 * M ^ 2 / M ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hM 3) hle
        _ = 2 / M := by field_simp [hM.ne']
    have hs2_le : s ^ 2 ≤ Real.sqrt X / 5 := by
      have hexp : 2 * s ^ 2 ≤ e := by
        have h := Real.pow_div_factorial_le_exp (2 * s) (by positivity) 2
        have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hfac] at h; dsimp only [e]; nlinarith
      have h25s4 : (5 * s ^ 2) ^ 2 ≤ X := by
        have hX_eq : X = 4 * Real.pi * s ^ 2 * e := by dsimp only [X]; rw [hs2]
        rw [hX_eq]
        have h8pi : (25 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_d4]
        calc (5 * s ^ 2) ^ 2 = 25 * (s ^ 2 * s ^ 2) := by ring
          _ ≤ (8 * Real.pi) * (s ^ 2 * s ^ 2) := mul_le_mul_of_nonneg_right h8pi (by positivity)
          _ = (4 * Real.pi * s ^ 2) * (2 * s ^ 2) := by ring
          _ ≤ (4 * Real.pi * s ^ 2) * e := mul_le_mul_of_nonneg_left hexp (by positivity)
      have hsr := Real.le_sqrt_of_sq_le h25s4
      linarith
    have hMX_le : (12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2 ≤ (M + X) ^ 3 := by
      have hsq_le : ((12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2) ^ 2 ≤ ((M + X) ^ 3) ^ 2 := by
        have hL : ((12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2) ^ 2 = (144 / 25 : ℝ) * M * X ^ 5 := by
          calc ((12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2) ^ 2
              = (144 / 25 : ℝ) * Real.sqrt M ^ 2 * Real.sqrt X ^ 2 * X ^ 4 := by ring
            _ = (144 / 25 : ℝ) * M * X * X ^ 4 := by rw [Real.sq_sqrt hM.le, Real.sq_sqrt hX_pos.le]
            _ = (144 / 25 : ℝ) * M * X ^ 5 := by ring
        have hR : ((M + X) ^ 3) ^ 2 - (144 / 25 : ℝ) * M * X ^ 5 =
            M ^ 6 + 6 * M ^ 5 * X + 15 * M ^ 4 * X ^ 2 + 20 * M ^ 3 * X ^ 3 +
              15 * M ^ 2 * X ^ 4 + (6 / 25 : ℝ) * M * X ^ 5 + X ^ 6 := by ring
        rw [hL]
        have hnn : 0 ≤ M ^ 6 + 6 * M ^ 5 * X + 15 * M ^ 4 * X ^ 2 + 20 * M ^ 3 * X ^ 3 +
            15 * M ^ 2 * X ^ 4 + (6 / 25 : ℝ) * M * X ^ 5 + X ^ 6 := by positivity
        linarith
      nlinarith [show 0 ≤ (12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2 by positivity,
        show 0 ≤ (M + X) ^ 3 by positivity]
    have hterm2 : s ^ 2 * X ^ 2 / (M + X) ^ 3 ≤ 1 / (12 * Real.sqrt M) := by
      have hsrM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
      rw [div_le_div_iff₀ (pow_pos hD_pos 3) (by positivity)]
      calc s ^ 2 * X ^ 2 * (12 * Real.sqrt M)
          ≤ (Real.sqrt X / 5) * X ^ 2 * (12 * Real.sqrt M) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2_le (sq_nonneg X)) (by positivity)
        _ = (12 / 5 : ℝ) * Real.sqrt M * Real.sqrt X * X ^ 2 := by ring
        _ ≤ 1 * (M + X) ^ 3 := by rw [one_mul]; exact hMX_le
    calc (2 * M ^ 2 - (s ^ 2 + (11 / 2 : ℝ) * s) * M * X + (s ^ 2 - (3 / 2 : ℝ) * s) * X ^ 2) / (M + X) ^ 3
        ≤ (2 * M ^ 2 + s ^ 2 * X ^ 2) / (M + X) ^ 3 :=
          div_le_div_of_nonneg_right hnum_le (pow_pos hD_pos 3).le
      _ = 2 * M ^ 2 / (M + X) ^ 3 + s ^ 2 * X ^ 2 / (M + X) ^ 3 := add_div _ _ _
      _ ≤ 2 / M + 1 / (12 * Real.sqrt M) := add_le_add hterm1 hterm2
  exact ⟨hd1, hd2, hbd⟩

/-- Global quadratic upper bound on `xiBLFunction M` for all `y, y_0 > 0`. -/
theorem xiBLFunction_quad_upper {M y0 y : ℝ} (hM : 0 < M) (hy0 : 0 < y0) (hy : 0 < y) :
    xiBLFunction M y ≤
      xiBLFunction M y0 + xiBLFunctionDeriv M y0 * (y - y0) +
        (1 / M + 1 / (24 * Real.sqrt M)) * (y - y0) ^ 2 := by
  let C : ℝ := 2 / M + 1 / (12 * Real.sqrt M)
  let h : ℝ → ℝ := fun t => xiBLFunction M y0 + xiBLFunctionDeriv M y0 * (t - y0) +
    (C / 2) * (t - y0) ^ 2 - xiBLFunction M t
  let h' : ℝ → ℝ := fun t => xiBLFunctionDeriv M y0 + C * (t - y0) - xiBLFunctionDeriv M t
  have hhd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h (h' t) t := fun t ht => by
    have hd1 := (xiBLFunction_deriv2_le hM (Set.mem_Ioi.mp ht)).1
    have hl : HasDerivAt (fun s => s - y0) 1 t := by simpa using (hasDerivAt_id t).sub_const y0
    have h1 : HasDerivAt (fun s => xiBLFunctionDeriv M y0 * (s - y0)) (xiBLFunctionDeriv M y0) t := by
      simpa using hl.const_mul (xiBLFunctionDeriv M y0)
    have h2 : HasDerivAt (fun s => (C / 2) * (s - y0) ^ 2) (C * (t - y0)) t := by
      refine ((hl.pow 2).const_mul (C / 2)).congr_deriv ?_; ring
    have hpoly : HasDerivAt (fun s => xiBLFunction M y0 + xiBLFunctionDeriv M y0 * (s - y0) + (C / 2) * (s - y0) ^ 2)
        (xiBLFunctionDeriv M y0 + C * (t - y0)) t := by
      convert (h1.const_add (xiBLFunction M y0)).add h2 using 1
    exact hpoly.sub hd1
  have hh'd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h' (C - xiBLFunctionDeriv2 M t) t := fun t ht => by
    have hd2 := (xiBLFunction_deriv2_le hM (Set.mem_Ioi.mp ht)).2.1
    have hl : HasDerivAt (fun s => s - y0) 1 t := by simpa using (hasDerivAt_id t).sub_const y0
    have hlin : HasDerivAt (fun s => xiBLFunctionDeriv M y0 + C * (s - y0)) C t := by
      simpa using (hl.const_mul C).const_add (xiBLFunctionDeriv M y0)
    exact hlin.sub hd2
  have hh'_mono : MonotoneOn h' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (continuousOn_of_forall_continuousAt fun t ht => (hh'd t ht).continuousAt)
      (fun t ht => (hh'd t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        rw [(hh'd t ht0).deriv]
        linarith [(xiBLFunction_deriv2_le hM ht0).2.2]
  have hh0 : h y0 = 0 := by dsimp only [h]; ring
  have hh'0 : h' y0 = 0 := by dsimp only [h']; ring
  have hh_nn : 0 ≤ h y := by
    rcases le_total y0 y with hle | hge
    · have hmono : MonotoneOn h (Set.Icc y0 y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc y0 y)
          (continuousOn_of_forall_continuousAt fun t ht => (hhd t (lt_of_lt_of_le hy0 ht.1)).continuousAt)
          (fun t ht => (hhd t (lt_of_lt_of_le hy0 (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
          fun t ht => by
            have hmem := interior_subset ht
            rw [(hhd t (lt_of_lt_of_le hy0 hmem.1)).deriv]
            have := hh'_mono (Set.mem_Ioi.mpr hy0) (Set.mem_Ioi.mpr (lt_of_lt_of_le hy0 hmem.1)) hmem.1
            linarith
      exact hh0 ▸ hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · have hanti : AntitoneOn h (Set.Icc y y0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc y y0)
          (continuousOn_of_forall_continuousAt fun t ht => (hhd t (lt_of_lt_of_le hy ht.1)).continuousAt)
          (fun t ht => (hhd t (lt_of_lt_of_le hy (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
          fun t ht => by
            have hmem := interior_subset ht
            rw [(hhd t (lt_of_lt_of_le hy hmem.1)).deriv]
            have := hh'_mono (Set.mem_Ioi.mpr (lt_of_lt_of_le hy hmem.1)) (Set.mem_Ioi.mpr hy0) hmem.2
            linarith
      exact hh0 ▸ hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
  have hC2 : C / 2 = 1 / M + 1 / (24 * Real.sqrt M) := by dsimp only [C]; ring
  dsimp only [h] at hh_nn; rw [hC2] at hh_nn; linarith

end

#print axioms xi_log_deriv12_formulas
#print axioms xi_rSeries_weighted_bounds
#print axioms xi_logDeriv2_sandwich
#print axioms xiBLFunction_deriv2_le
#print axioms xiBLFunction_quad_upper

end ExactFlickerTheorem.RiemannHypothesis.Research.XiLogDerivAndBLEnvelope
