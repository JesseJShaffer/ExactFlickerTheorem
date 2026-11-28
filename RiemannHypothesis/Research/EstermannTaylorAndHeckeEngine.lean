module

public import RiemannHypothesis.Research.EstermannSplitAbelEngine
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EstermannTaylorAndHeckeEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannSplitAbelEngine

@[expose] public section

/-!
# Estermann 1948 Entire-Taylor & Effective Hecke 1918 Engine (`GRH57a` Module 2A-2)

Built on `EstermannSplitAbelEngine`:
1. **Unified Master Estermann Entire-Taylor Lower Bound:** Truncated Taylor lower bound for
   `LSeries a` with `0 ≤ a`, `a 1 = 1`, `abscissaOfAbsConv a ≤ 1`, and polar subtraction
   `g(z) = F(z) - λ/(z - 1)` bounded by `B` on `sphere 2 R`, plus instantiation on
   `F₁(s) = ζ(s) L(s, χ₁)` (`R = 3/2`, `B₁ = 150 √q₁`).
2. **Effective Hecke (1918):** Real-zero existence when `L(1, χ₁) < 1 / (100 log(3q₁))` and
   sharp two-sided bracket `L(1, χ₁) / (29 log(3q₁)²) ≤ 1 - β₁ < 5 L(1, χ₁)`.
-/

-- ============================================================================
-- SECTION 1: UNIFIED MASTER ESTERMANN ENTIRE-TAYLOR LOWER BOUND
-- ============================================================================

private lemma iteratedDeriv_sub_one_inv (n : ℕ) :
    ∀ z : ℂ, z ≠ 1 →
      iteratedDeriv n (fun w : ℂ => (w - 1)⁻¹) z =
        (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) * (z - 1) ^ (-(n + 1 : ℤ)) := by
  induction n with
  | zero => intro z _; simp [zpow_neg]
  | succ n ih =>
    intro z hz
    have hev : iteratedDeriv n (fun w : ℂ => (w - 1)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ => (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) * ((w - 1)⁻¹) ^ (n + 1) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => by
        rw [ih w hw, show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, ← inv_pow]
    have hinv : HasDerivAt (fun w : ℂ => (w - 1)⁻¹) (-((z - 1)⁻¹) ^ 2) z :=
      (((hasDerivAt_id z).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz)).congr_deriv
        (by rw [neg_div, one_div, inv_pow]; rfl)
    have hpow : HasDerivAt (fun w : ℂ => ((w - 1)⁻¹) ^ (n + 1))
        ((n + 1 : ℂ) * ((z - 1)⁻¹) ^ n * (-((z - 1)⁻¹) ^ 2)) z := by
      convert hinv.pow (n + 1) using 1
      rw [Nat.add_sub_cancel]; push_cast; ring
    rw [iteratedDeriv_succ, hev.deriv_eq, (hpow.const_mul ((-1 : ℂ) ^ n * (Nat.factorial n : ℂ))).deriv,
      Nat.factorial_succ, pow_succ, show -(↑(n + 1) + 1 : ℤ) = -((n + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow]
    push_cast; ring

open scoped ComplexOrder in
theorem estermann_taylor_lower_bound_of_LSeries_nonneg
    (a : ℕ → ℂ) (ha0 : 0 ≤ a) (ha1 : a 1 = 1)
    (habs : LSeries.abscissaOfAbsConv a ≤ 1)
    (F g : ℂ → ℂ) {lam R B : ℝ} (_hlam : 0 ≤ lam) (hR : 1 < R) (hB : 0 < B)
    (hg_diff : DiffContOnCl ℂ g (Metric.ball 2 R))
    (hFg : ∀ z ∈ Metric.ball (2 : ℂ) R, z ≠ 1 → g z = F z - (lam : ℂ) / (z - 1))
    (hFL : ∀ z : ℂ, 1 < z.re → F z = LSeries a z)
    (hBd : ∀ z ∈ Metric.sphere (2 : ℂ) R, ‖g z‖ ≤ B)
    {s : ℝ} (hs_lo : 2 - R < s) (hs_lt : s < 1) {M : ℕ} (hM : 1 ≤ M) :
    1 - lam * (2 - s) ^ M / (1 - s) -
        B * ((2 - s) / R) ^ M / (1 - (2 - s) / R) ≤ (F (s : ℂ)).re := by
  have hs_ball : (s : ℂ) ∈ Metric.ball (2 : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm,
      show (s : ℂ) - 2 = ((s - 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    linarith
  have hs_ne1 : (s : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hFs_eq : F (s : ℂ) = g (s : ℂ) + (lam : ℂ) / ((s : ℂ) - 1) := by
    linear_combination -(hFg (s : ℂ) hs_ball hs_ne1)
  let b : ℕ → ℂ := fun n => (Nat.factorial n : ℂ)⁻¹ • ((s : ℂ) - 2) ^ n • iteratedDeriv n g 2
  have hsum_g : HasSum b (g (s : ℂ)) :=
    Complex.hasSum_taylorSeries_on_ball hg_diff.differentiableOn hs_ball
  have hsplit_g : g (s : ℂ) = ∑ n ∈ Finset.range M, b n + ∑' n : ℕ, b (n + M) := by
    rw [← hsum_g.tsum_eq, ← hsum_g.summable.sum_add_tsum_nat_add M]
  have habs_lt2 : LSeries.abscissaOfAbsConv a < (2 : ℝ) :=
    lt_of_le_of_lt habs (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have hg_ev : g =ᶠ[𝓝 (2 : ℂ)] fun z => LSeries a z - (lam : ℂ) / (z - 1) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (2 : ℂ) zero_lt_one) fun z hz => ?_
    have hzre : 1 < z.re := by
      have h := Complex.abs_re_le_norm (z - 2)
      rw [Complex.sub_re, show (2 : ℂ).re = 2 by norm_num] at h
      linarith [(abs_lt.mp (h.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz))).1]
    have hzne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hzre; exact lt_irrefl 1 hzre
    rw [hFg z (Metric.ball_subset_ball hR.le hz) hzne1, hFL z hzre]
  have hL_an : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using habs_lt2)
  have hPole_an : AnalyticAt ℂ (fun z : ℂ => (lam : ℂ) / (z - 1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  let c : ℕ → ℝ := fun n =>
    (Nat.factorial n : ℝ)⁻¹ * ((-1 : ℂ) ^ n * iteratedDeriv n (LSeries a) 2).re
  have hc_nn : ∀ n : ℕ, 0 ≤ c n ∧
      (-1 : ℂ) ^ n * iteratedDeriv n (LSeries a) 2 =
        ((((-1 : ℂ) ^ n * iteratedDeriv n (LSeries a) 2).re : ℝ) : ℂ) := fun n => by
    have halt := Complex.nonneg_iff.mp (by simpa using LSeries.iteratedDeriv_alternating ha0 habs_lt2 n)
    exact ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) halt.1, Complex.ext rfl (by simp [← halt.2])⟩
  have hb_re : ∀ n : ℕ, (b n).re = (c n - lam) * (2 - s) ^ n := fun n => by
    have hderiv_g : iteratedDeriv n g 2 =
        iteratedDeriv n (LSeries a) 2 - (lam : ℂ) * (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) := by
      rw [hg_ev.iteratedDeriv_eq, iteratedDeriv_fun_sub hL_an.contDiffAt hPole_an.contDiffAt]
      have heq : (fun z : ℂ => (lam : ℂ) / (z - 1)) = (lam : ℂ) • (fun z : ℂ => (z - 1)⁻¹) := by
        ext z; simp [div_eq_mul_inv, smul_eq_mul]
      rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_sub_one_inv n 2 (by norm_num),
        show (2 : ℂ) - 1 = 1 by norm_num, one_zpow, mul_one, smul_eq_mul]
      ring
    have hs2 : ((s : ℂ) - 2) ^ n = (-1 : ℂ) ^ n * (((2 - s : ℝ) ^ n : ℝ) : ℂ) := by
      rw [show (s : ℂ) - 2 = (-1 : ℂ) * ((2 - s : ℝ) : ℂ) by push_cast; ring, mul_pow,
        Complex.ofReal_pow]
    have hfn : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hneg1_sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hb_eq : b n = ((((c n - lam) * (2 - s) ^ n : ℝ) : ℂ)) := by
      dsimp only [b]
      rw [smul_eq_mul, smul_eq_mul, hderiv_g, hs2]
      calc (Nat.factorial n : ℂ)⁻¹ *
            ((-1 : ℂ) ^ n * (((2 - s : ℝ) ^ n : ℝ) : ℂ) *
              (iteratedDeriv n (LSeries a) 2 - (lam : ℂ) * (-1 : ℂ) ^ n * (Nat.factorial n : ℂ)))
          = ((Nat.factorial n : ℂ)⁻¹ * ((-1 : ℂ) ^ n * iteratedDeriv n (LSeries a) 2) -
              (lam : ℂ) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
                ((Nat.factorial n : ℂ)⁻¹ * (Nat.factorial n : ℂ))) *
              (((2 - s : ℝ) ^ n : ℝ) : ℂ) := by ring
        _ = ((Nat.factorial n : ℂ)⁻¹ * ((((-1 : ℂ) ^ n * iteratedDeriv n (LSeries a) 2).re : ℝ) : ℂ) -
              (lam : ℂ)) * (((2 - s : ℝ) ^ n : ℝ) : ℂ) := by
              rw [hneg1_sq, inv_mul_cancel₀ hfn, mul_one, mul_one, ← (hc_nn n).2]
        _ = (((c n - lam) * (2 - s) ^ n : ℝ) : ℂ) := by dsimp only [c]; push_cast; ring
    rw [hb_eq, Complex.ofReal_re]
  have hc0 : 1 ≤ c 0 := by
    have hL2_sum := LSeriesSummable_of_abscissaOfAbsConv_lt_re (s := 2) (by simpa using habs_lt2)
    have hc0_eq : c 0 = ∑' k : ℕ, (LSeries.term a 2 k).re := by
      dsimp only [c]
      rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, one_mul, iteratedDeriv_zero]
      unfold LSeries
      exact (Complex.hasSum_re hL2_sum.hasSum).tsum_eq.symm
    rw [hc0_eq]
    have hterm_nn : ∀ k : ℕ, 0 ≤ (LSeries.term a 2 k).re := fun k => by
      rcases eq_or_ne k 0 with rfl | hk
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hk]
        have hak := Complex.nonneg_iff.mp (ha0 k)
        have ha_eq : a k = ((a k).re : ℂ) := Complex.ext rfl (by simp [← hak.2])
        have hcp2 : (k : ℂ) ^ (2 : ℂ) = (((k : ℝ) ^ 2 : ℝ) : ℂ) := by norm_cast
        rw [ha_eq, hcp2, ← Complex.ofReal_div, Complex.ofReal_re]
        exact div_nonneg hak.1 (by positivity)
    have h1 := (Complex.hasSum_re hL2_sum.hasSum).summable.le_tsum 1 (fun k _ => hterm_nn k)
    have hterm1 : (LSeries.term a 2 1).re = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero, ha1]; simp
    linarith
  have hfin_ge : 1 + lam / (1 - s) - lam * (2 - s) ^ M / (1 - s) ≤
      (∑ n ∈ Finset.range M, b n).re := by
    have hsum_re : (∑ n ∈ Finset.range M, b n).re =
        (∑ n ∈ Finset.range M, c n * (2 - s) ^ n) - lam * ∑ n ∈ Finset.range M, (2 - s) ^ n := by
      rw [Complex.re_sum]; simp_rw [hb_re, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc_sum_ge : 1 ≤ ∑ n ∈ Finset.range M, c n * (2 - s) ^ n := by
      have h0 := Finset.single_le_sum (f := fun n => c n * (2 - s) ^ n)
        (fun n _ => mul_nonneg (hc_nn n).1 (pow_nonneg (by linarith) n)) (Finset.mem_range.mpr hM)
      rw [pow_zero, mul_one] at h0; exact hc0.trans h0
    rw [hsum_re, geom_sum_eq (by linarith : (2 - s : ℝ) ≠ 1),
      show (2 - s : ℝ) - 1 = 1 - s by ring]
    have : 1 - lam * (((2 - s) ^ M - 1) / (1 - s)) =
        1 + lam / (1 - s) - lam * (2 - s) ^ M / (1 - s) := by
      field_simp [show 1 - s ≠ 0 by linarith]; ring
    linarith
  set q : ℝ := (2 - s) / R
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htail_ge : -(B * q ^ M / (1 - q)) ≤ (∑' n : ℕ, b (n + M)).re := by
    have hb_norm : ∀ m : ℕ, ‖b m‖ ≤ B * q ^ m := fun m => by
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
        (by linarith : 0 < R) hg_diff hBd
      have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hnorm_s2 : ‖((s : ℂ) - 2) ^ m‖ = (2 - s) ^ m := by
        rw [norm_pow, show (s : ℂ) - 2 = ((s - 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonpos (by linarith)]
        simp [neg_sub]
      dsimp only [b]
      rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, hnorm_s2]
      calc (Nat.factorial m : ℝ)⁻¹ * ((2 - s) ^ m * ‖iteratedDeriv m g 2‖)
          ≤ (Nat.factorial m : ℝ)⁻¹ * ((2 - s) ^ m * ((Nat.factorial m : ℝ) * B / R ^ m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcauchy (pow_nonneg (by linarith) m)) (by positivity)
        _ = B * ((2 - s) / R) ^ m := by rw [div_pow]; field_simp [hfm, (show R ≠ 0 by linarith)]
    have hgeom : Summable (fun n : ℕ => (B * q ^ M) * q ^ n) :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left (B * q ^ M)
    have hnorm_sum : Summable (fun n : ℕ => ‖b (n + M)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => (hb_norm (n + M)).trans_eq (by rw [pow_add]; ring)) hgeom
    have htsum_le : ∑' n : ℕ, ‖b (n + M)‖ ≤ B * q ^ M / (1 - q) :=
      (hnorm_sum.tsum_le_tsum (fun n => (hb_norm (n + M)).trans_eq (by rw [pow_add]; ring)) hgeom).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1, div_eq_mul_inv])
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans
      ((norm_tsum_le_tsum_norm hnorm_sum).trans htsum_le))).1
  have hpole_re : ((lam : ℂ) / ((s : ℂ) - 1)).re = -(lam / (1 - s)) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp [show 1 - s ≠ 0 by linarith, show s - 1 ≠ 0 by linarith]; ring
  rw [hFs_eq, Complex.add_re, hsplit_g, Complex.add_re, hpole_re]
  linarith

open scoped ComplexOrder in
theorem estermann_taylor_half_lower_bound
    (a : ℕ → ℂ) (ha0 : 0 ≤ a) (ha1 : a 1 = 1)
    (habs : LSeries.abscissaOfAbsConv a ≤ 1)
    (F g : ℂ → ℂ) {lam B : ℝ} (hlam : 0 ≤ lam) (hB : 0 < B)
    (hg_diff : DiffContOnCl ℂ g (Metric.ball 2 (3 / 2)))
    (hFg : ∀ z ∈ Metric.ball (2 : ℂ) (3 / 2), z ≠ 1 → g z = F z - (lam : ℂ) / (z - 1))
    (hFL : ∀ z : ℂ, 1 < z.re → F z = LSeries a z)
    (hBd : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖g z‖ ≤ B)
    {s : ℝ} (hs_lo : (7 / 8 : ℝ) ≤ s) (hs_lt : s < 1) :
    let M : ℕ := max 1 (Nat.ceil (Real.log (8 * B) / Real.log (4 / 3)))
    1 / 2 - lam * (2 - s) ^ M / (1 - s) ≤ (F (s : ℂ)).re := by
  intro M
  have hbase := estermann_taylor_lower_bound_of_LSeries_nonneg a ha0 ha1 habs F g hlam
    (by norm_num : (1 : ℝ) < 3 / 2) hB hg_diff hFg hFL hBd (by linarith) hs_lt (M := M) (le_max_left 1 _)
  set q : ℝ := (2 - s) / (3 / 2 : ℝ)
  have h_err : B * q ^ M / (1 - q) ≤ 1 / 2 := by
    have hstep1 : B * q ^ M / (1 - q) ≤ 4 * B * (3 / 4 : ℝ) ^ M := by
      calc B * q ^ M / (1 - q)
          ≤ B * (3 / 4 : ℝ) ^ M / (1 / 4 : ℝ) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp only [q]; linarith)
                (by dsimp only [q]; linarith) M) hB.le)
              (by norm_num) (by dsimp only [q]; linarith)
        _ = 4 * B * (3 / 4 : ℝ) ^ M := by ring
    by_cases h8B : 8 * B ≤ 1
    · have : 4 * B * (3 / 4 : ℝ) ^ M ≤ 4 * B * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      linarith
    · have h8B_gt : 1 < 8 * B := not_le.mp h8B
      have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
      have hlog_le : Real.log (8 * B) ≤ Real.log ((4 / 3 : ℝ) ^ M) := by
        rw [Real.log_pow]
        exact (div_le_iff₀ hlog43).mp
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
      have hpow_ge : 8 * B ≤ (4 / 3 : ℝ) ^ M :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
      have hinv_le : (3 / 4 : ℝ) ^ M ≤ (8 * B)⁻¹ := by
        rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, inv_pow]
        exact inv_anti₀ (by positivity) hpow_ge
      calc B * q ^ M / (1 - q) ≤ 4 * B * (3 / 4 : ℝ) ^ M := hstep1
        _ ≤ 4 * B * (8 * B)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 1 / 2 := by field_simp [hB.ne']; ring
  linarith

theorem estermann_one_char_lower_bound {q₁ : ℕ} [NeZero q₁] {χ₁ : DirichletCharacter ℂ q₁}
    (hχ₁ : χ₁ ≠ 1) (hχ₁2 : χ₁ ^ 2 = 1) {s : ℝ} (hs_lo : (7 / 8 : ℝ) ≤ s) (hs_lt : s < 1) :
    let B₁ : ℝ := 150 * Real.sqrt (q₁ : ℝ)
    let M₁ : ℕ := max 1 (Nat.ceil (Real.log (8 * B₁) / Real.log (4 / 3)))
    1 / 2 - (DirichletCharacter.LFunction χ₁ 1).re * (2 - s) ^ M₁ / (1 - s) ≤
      (riemannZeta (s : ℂ) * DirichletCharacter.LFunction χ₁ (s : ℂ)).re := by
  intro B₁ M₁
  have hq₁3 : 3 ≤ q₁ := (three_le_of_char_ne_one hχ₁).1
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; positivity
  set lam₁ : ℝ := (DirichletCharacter.LFunction χ₁ 1).re
  have hlam₁_pos : 0 < lam₁ := LFunction_apply_one_re_pos hχ₁ hχ₁2
  have hlam₁_C : (lam₁ : ℂ) = DirichletCharacter.LFunction χ₁ 1 :=
    Complex.ext rfl (by simpa using (LFunction_im_eq_zero_of_real hχ₁ hχ₁2 1).symm)
  let F₁ : ℂ → ℂ := fun z => riemannZeta z * DirichletCharacter.LFunction χ₁ z
  let g₁ : ℂ → ℂ := fun z =>
    dslope (DirichletCharacter.LFunction χ₁) 1 z +
      riemannZeta₀ z * DirichletCharacter.LFunction χ₁ z
  have hg₁_diff : DiffContOnCl ℂ g₁ (Metric.ball 2 (3 / 2)) := by
    have hd_dslope : Differentiable ℂ (dslope (DirichletCharacter.LFunction χ₁) 1) := by
      rw [← differentiableOn_univ, differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : ℂ)),
        differentiableOn_univ]
      exact DirichletCharacter.differentiable_LFunction hχ₁
    exact (hd_dslope.add (differentiable_riemannZeta₀.mul
      (DirichletCharacter.differentiable_LFunction hχ₁))).diffContOnCl
  have hFg₁ : ∀ z ∈ Metric.ball (2 : ℂ) (3 / 2), z ≠ 1 →
      g₁ z = F₁ z - (lam₁ : ℂ) / (z - 1) := fun z _ hz1 => by
    dsimp only [g₁, F₁]
    rw [dslope_of_ne _ hz1, slope_def_field, riemannZeta_eq_inv_sub_add hz1, hlam₁_C]
    field_simp [sub_ne_zero.mpr hz1]; ring
  have hFL₁ : ∀ z : ℂ, 1 < z.re → F₁ z = LSeries (χ₁.zetaMul ·) z := fun z hz => by
    dsimp only [F₁]
    rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
    · simp only [DirichletCharacter.LFunction_eq_LSeries χ₁ hz]
      congr 1
      · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz,
          ← ArithmeticFunction.natCoe_apply]
      · exact LSeries_congr χ₁.apply_eq_toArithmeticFunction_apply z
    · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
    · exact (LSeriesSummable_congr _ fun h => (χ₁.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
        DirichletCharacter.LSeriesSummable_of_one_lt_re χ₁ hz
  have habs₁ : LSeries.abscissaOfAbsConv (χ₁.zetaMul ·) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h => χ₁.LSeriesSummable_zetaMul h
  have hBd₁ : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖g₁ z‖ ≤ B₁ := fun z hz => by
    have hzn : ‖z - 2‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzre : (1 / 2 : ℝ) ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - 2)
      rw [Complex.sub_re, show (2 : ℂ).re = 2 by norm_num, hzn] at h
      linarith [(abs_le.mp h).1]
    have hznorm : ‖z‖ ≤ 7 / 2 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 7 / 2 := by rw [hzn, show ‖(2 : ℂ)‖ = 2 by norm_num]; norm_num
    have hzm1_ge : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have htri := norm_sub_norm_le (z - 2) (-1 : ℂ)
      rw [show (z - 2) - (-1 : ℂ) = z - 1 by ring, hzn, norm_neg, norm_one] at htri
      linarith
    have hz1 : z ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hzm1_ge; linarith
    have hL_bd : ‖DirichletCharacter.LFunction χ₁ z‖ ≤ 14 * Real.sqrt (q₁ : ℝ) :=
      (LFunction_norm_le_four_sqrt_of_half_le_re hχ₁ hzre).trans (by
        calc 4 * ‖z‖ * Real.sqrt (q₁ : ℝ) ≤ 4 * (7 / 2) * Real.sqrt (q₁ : ℝ) := by gcongr
          _ = 14 * Real.sqrt (q₁ : ℝ) := by ring)
    have hlog_sqrt : Real.log (3 * (q₁ : ℝ)) ≤ 4 * Real.sqrt (q₁ : ℝ) := by
      have hlog1 : Real.log (3 * (q₁ : ℝ)) = 2 * Real.log (Real.sqrt (3 * (q₁ : ℝ))) := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ 3 * (q₁ : ℝ)), Real.log_pow]; norm_num
      have hlog2 := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 3 * (q₁ : ℝ)))).trans
        (by linarith : Real.sqrt (3 * (q₁ : ℝ)) - 1 ≤ Real.sqrt (3 * (q₁ : ℝ)))
      have hsqrt3 : Real.sqrt (3 * (q₁ : ℝ)) ≤ 2 * Real.sqrt (q₁ : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h34 : Real.sqrt 3 ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg (q₁ : ℝ)]
      linarith
    have hdslope_bd : ‖dslope (DirichletCharacter.LFunction χ₁) 1 z‖ ≤ 36 * Real.sqrt (q₁ : ℝ) := by
      rw [dslope_of_ne _ hz1, slope_def_field, norm_div]
      have hnum : ‖DirichletCharacter.LFunction χ₁ z - DirichletCharacter.LFunction χ₁ 1‖ ≤
          18 * Real.sqrt (q₁ : ℝ) :=
        (norm_sub_le _ _).trans (by linarith [(LFunction_norm_le_log_at_one hχ₁).1.trans hlog_sqrt])
      calc ‖DirichletCharacter.LFunction χ₁ z - DirichletCharacter.LFunction χ₁ 1‖ / ‖z - 1‖
          ≤ (18 * Real.sqrt (q₁ : ℝ)) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hzm1_ge
        _ = 36 * Real.sqrt (q₁ : ℝ) := by ring
    have hzeta0_bd : ‖riemannZeta₀ z‖ ≤ 8 := by
      have hzm1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      rw [show riemannZeta₀ z = (riemannZeta₁ z - 1) / (z - 1) by
        rw [riemannZeta₁, add_sub_cancel_left, mul_div_cancel_left₀ _ hzm1_ne], norm_div]
      calc ‖riemannZeta₁ z - 1‖ / ‖z - 1‖
          ≤ (‖z - 1‖ * (1 + ‖z‖ / z.re)) / ‖z - 1‖ :=
            div_le_div_of_nonneg_right (riemannZeta₁_sub_one_norm_le_of_re_pos (by linarith)) (norm_nonneg _)
        _ = 1 + ‖z‖ / z.re := mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hzm1_ne)
        _ ≤ 1 + (7 / 2) / (1 / 2) := by gcongr
        _ = 8 := by norm_num
    calc ‖g₁ z‖
        ≤ ‖dslope (DirichletCharacter.LFunction χ₁) 1 z‖ +
            ‖riemannZeta₀ z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 36 * Real.sqrt (q₁ : ℝ) + 8 * (14 * Real.sqrt (q₁ : ℝ)) := by gcongr
      _ ≤ 150 * Real.sqrt (q₁ : ℝ) := by nlinarith [Real.sqrt_nonneg (q₁ : ℝ)]
  exact estermann_taylor_half_lower_bound (χ₁.zetaMul ·) (DirichletCharacter.zetaMul_nonneg hχ₁2)
    (by simp [χ₁.isMultiplicative_zetaMul.map_one]) habs₁ F₁ g₁ hlam₁_pos.le hB₁_pos hg₁_diff
    hFg₁ hFL₁ hBd₁ hs_lo hs_lt

-- ============================================================================
-- SECTION 2: EFFECTIVE HECKE (1918) REAL ZERO EXISTENCE & BRACKET
-- ============================================================================

theorem two_sevenths_lt_log_four_thirds : (2 / 7 : ℝ) < Real.log (4 / 3 : ℝ) := by
  have hexp1 : Real.exp 1 < (271829 / 100000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 2 < (4 / 3 : ℝ) ^ 7 := by
    rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_natCast_mul]; norm_num]
    exact lt_trans (pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 2) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  linarith

theorem exp_three_quarters_lt_five_halves : Real.exp (3 / 4 : ℝ) < 5 / 2 := by
  have hexp1 : Real.exp 1 < (271829 / 100000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (3 / 4 : ℝ)) ^ 4 < (5 / 2 : ℝ) ^ 4 := by
    rw [show (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num]
    exact lt_trans (pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow

private lemma hecke_M_le_fifteen_log {q₁ : ℕ} (hq₁ : 3 ≤ q₁) :
    let B₁ : ℝ := 150 * Real.sqrt (q₁ : ℝ)
    let M₁ : ℕ := max 1 (Nat.ceil (Real.log (8 * B₁) / Real.log (4 / 3)))
    (M₁ : ℝ) ≤ 15 * Real.log (3 * (q₁ : ℝ)) := by
  intro B₁ M₁
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  set L : ℝ := Real.log (3 * (q₁ : ℝ))
  have hL2 : 2 < L := by
    have hexp1 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 2 < 9 := by
      have hsq : (Real.exp 1) ^ 2 < 3 ^ 2 :=
        pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_natCast_mul, Nat.cast_two, mul_one] at hsq
      linarith
    have h3q : (9 : ℝ) ≤ 3 * (q₁ : ℝ) := by
      have : (3 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
      linarith
    have h := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le hexp2 h3q)
    rwa [Real.log_exp] at h
  have hlog1200 : Real.log (1200 : ℝ) < 36 / 5 := by
    have hexp_gt : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (1200 : ℝ) ^ 5 < (Real.exp 1) ^ 36 :=
      lt_trans (by norm_num : (1200 : ℝ) ^ 5 < (271828 / 100000 : ℝ) ^ 36)
        (pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num))
    rw [← Real.exp_natCast_mul, mul_one] at hpow
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog; linarith
  have hlog_8B : Real.log (8 * B₁) < (385 / 100 : ℝ) * L := by
    have hlog_q : Real.log (q₁ : ℝ) < L - 1 := by
      rw [show L = Real.log 3 + Real.log (q₁ : ℝ) from Real.log_mul (by norm_num) hq₁_pos.ne']
      linarith [one_lt_log_three]
    rw [show 8 * B₁ = 1200 * Real.sqrt (q₁ : ℝ) by dsimp only [B₁]; ring,
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hq₁_pos).ne', Real.log_sqrt hq₁_pos.le]
    linarith
  have h8B_ge1 : (1 : ℝ) ≤ 8 * B₁ := by
    have : (1 : ℝ) ≤ Real.sqrt (q₁ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by linarith : 1 ≤ q₁))
    dsimp only [B₁]; linarith
  have hratio_lt : Real.log (8 * B₁) / Real.log (4 / 3 : ℝ) < 14 * L := by
    calc Real.log (8 * B₁) / Real.log (4 / 3 : ℝ)
        < ((385 / 100 : ℝ) * L) / Real.log (4 / 3 : ℝ) :=
          div_lt_div_of_pos_right hlog_8B (Real.log_pos (by norm_num))
      _ < ((385 / 100 : ℝ) * L) / (2 / 7 : ℝ) :=
          div_lt_div_of_pos_left (by positivity) (by norm_num) two_sevenths_lt_log_four_thirds
      _ = (2695 / 200 : ℝ) * L := by ring
      _ ≤ 14 * L := by linarith
  have hceil_lt : (Nat.ceil (Real.log (8 * B₁) / Real.log (4 / 3)) : ℝ) < 15 * L :=
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h8B_ge1)
      (Real.log_pos (by norm_num)).le)).trans (by linarith)
  by_cases hmax : 1 ≤ Nat.ceil (Real.log (8 * B₁) / Real.log (4 / 3))
  · rw [show M₁ = Nat.ceil (Real.log (8 * B₁) / Real.log (4 / 3)) from max_eq_right hmax]
    exact hceil_lt.le
  · rw [show M₁ = 1 from max_eq_left (le_of_not_ge hmax), Nat.cast_one]
    linarith

theorem effective_hecke_real_zero_and_bracket {q₁ : ℕ} [NeZero q₁]
    {χ₁ : DirichletCharacter ℂ q₁} (hχ₁ : χ₁ ≠ 1) (hχ₁2 : χ₁ ^ 2 = 1) :
    ((DirichletCharacter.LFunction χ₁ 1).re < 1 / (100 * Real.log (3 * (q₁ : ℝ))) →
      ∃ β₁ : ℝ, 1 - 1 / (20 * Real.log (3 * (q₁ : ℝ))) < β₁ ∧ β₁ < 1 ∧
        DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0) ∧
    (∀ β₁ : ℝ, 1 - 1 / (20 * Real.log (3 * (q₁ : ℝ))) ≤ β₁ → β₁ < 1 →
      DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 →
      (DirichletCharacter.LFunction χ₁ 1).re / (29 * (Real.log (3 * (q₁ : ℝ))) ^ 2) ≤ 1 - β₁ ∧
      1 - β₁ < 5 * (DirichletCharacter.LFunction χ₁ 1).re) := by
  obtain ⟨hq₁3, hL2⟩ := three_le_of_char_ne_one hχ₁
  set L : ℝ := Real.log (3 * (q₁ : ℝ))
  have hL_pos : 0 < L := by linarith
  set B₁ : ℝ := 150 * Real.sqrt (q₁ : ℝ)
  set M₁ : ℕ := max 1 (Nat.ceil (Real.log (8 * B₁) / Real.log (4 / 3)))
  have hM₁_le : (M₁ : ℝ) ≤ 15 * L := hecke_M_le_fifteen_log hq₁3
  have hpow_lt : ∀ s : ℝ, 1 - 1 / (20 * L) ≤ s → s < 1 → (2 - s) ^ M₁ < 5 / 2 := fun s hs_lo _ => by
    calc (2 - s) ^ M₁ ≤ (Real.exp (1 - s)) ^ M₁ :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (1 - s)]) M₁
      _ = Real.exp ((M₁ : ℝ) * (1 - s)) := by rw [← Real.exp_natCast_mul, mul_comm]
      _ ≤ Real.exp (3 / 4 : ℝ) := Real.exp_le_exp.mpr (by
            calc (M₁ : ℝ) * (1 - s) ≤ (15 * L) * (1 / (20 * L)) :=
                  mul_le_mul hM₁_le (by linarith) (by linarith) (by positivity)
              _ = 3 / 4 := by field_simp [hL_pos.ne']; ring)
      _ < 5 / 2 := exp_three_quarters_lt_five_halves
  have h78_le : (7 / 8 : ℝ) ≤ 1 - 1 / (20 * L) := by
    have : 1 / (20 * L) ≤ 1 / 40 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hL1_pos : 0 < (DirichletCharacter.LFunction χ₁ 1).re := LFunction_apply_one_re_pos hχ₁ hχ₁2
  refine ⟨?_, ?_⟩
  · intro hsmall
    set s₀ : ℝ := 1 - 1 / (20 * L)
    have hs₀_lt1 : s₀ < 1 := by dsimp only [s₀]; linarith [show 0 < 1 / (20 * L) by positivity]
    have hlow := estermann_one_char_lower_bound hχ₁ hχ₁2 h78_le hs₀_lt1
    have hlam_bd : (DirichletCharacter.LFunction χ₁ 1).re * (2 - s₀) ^ M₁ / (1 - s₀) < 1 / 2 := by
      have hnum : (DirichletCharacter.LFunction χ₁ 1).re * (2 - s₀) ^ M₁ <
          (1 / (100 * L)) * (5 / 2) :=
        mul_lt_mul'' hsmall (hpow_lt s₀ le_rfl hs₀_lt1) hL1_pos.le (pow_nonneg (by linarith) M₁)
      have hdiv : (DirichletCharacter.LFunction χ₁ 1).re * (2 - s₀) ^ M₁ / (1 - s₀) <
          (1 / (100 * L)) * (5 / 2) / (1 / (20 * L)) := by
        rw [show 1 - s₀ = 1 / (20 * L) by dsimp only [s₀]; ring]
        exact div_lt_div_of_pos_right hnum (by positivity)
      have heq : (1 / (100 * L)) * (5 / 2) / (1 / (20 * L)) = 1 / 2 := by
        field_simp [hL_pos.ne']; ring
      linarith
    have hF_pos : 0 < (riemannZeta (s₀ : ℂ) * DirichletCharacter.LFunction χ₁ (s₀ : ℂ)).re := by
      dsimp only [B₁, M₁] at hlow ⊢; linarith
    have hzeta_neg := riemannZeta_neg_on_Ioo_zero_one (by linarith : 0 < s₀) hs₀_lt1
    rw [Complex.mul_re, hzeta_neg.1, LFunction_im_eq_zero_of_real hχ₁ hχ₁2 s₀, mul_zero, sub_zero] at hF_pos
    have hLs₀_neg : (DirichletCharacter.LFunction χ₁ (s₀ : ℂ)).re < 0 := by
      by_contra hge
      have : (riemannZeta (s₀ : ℂ)).re * (DirichletCharacter.LFunction χ₁ (s₀ : ℂ)).re ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hzeta_neg.2.le (not_lt.mp hge)
      linarith
    let f : ℝ → ℝ := fun x => (DirichletCharacter.LFunction χ₁ (x : ℂ)).re
    have hf_cont : ContinuousOn f (Set.Icc s₀ 1) :=
      (Complex.continuous_re.comp
        ((DirichletCharacter.differentiable_LFunction hχ₁).continuous.comp
          Complex.continuous_ofReal)).continuousOn
    obtain ⟨β₁, hβ₁_mem, hβ₁_eq⟩ := intermediate_value_Icc hs₀_lt1.le hf_cont
      ⟨hLs₀_neg.le, by simpa [f] using hL1_pos.le⟩
    refine ⟨β₁, lt_of_le_of_ne hβ₁_mem.1 (fun h => by dsimp only [f] at hβ₁_eq; rw [← h] at hβ₁_eq; linarith),
      lt_of_le_of_ne hβ₁_mem.2 (fun h => by dsimp only [f] at hβ₁_eq; rw [h, Complex.ofReal_one] at hβ₁_eq; linarith),
      Complex.ext (by simpa [f] using hβ₁_eq) (by simpa using LFunction_im_eq_zero_of_real hχ₁ hχ₁2 β₁)⟩
  · intro β₁ hβ₁_lo hβ₁_lt hβ₁_zero
    let f : ℝ → ℝ := fun x => (DirichletCharacter.LFunction χ₁ (x : ℂ)).re
    have hf_cont : ContinuousOn f (Set.Icc β₁ 1) :=
      (Complex.continuous_re.comp
        ((DirichletCharacter.differentiable_LFunction hχ₁).continuous.comp
          Complex.continuous_ofReal)).continuousOn
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f _ hβ₁_lt hf_cont
      (fun x _ => ((DirichletCharacter.differentiable_LFunction hχ₁ (x : ℂ)).hasDerivAt).real_of_complex)
    have hc_lo : 1 - 1 / L ≤ c := by
      have : 1 / (20 * L) ≤ 1 / L := div_le_div_of_nonneg_left zero_le_one hL_pos (by linarith)
      linarith [hc_mem.1]
    have hc_bd : (deriv (DirichletCharacter.LFunction χ₁) (c : ℂ)).re ≤ 29 * L ^ 2 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (LFunction_deriv_norm_le_log_sq_on_strip hχ₁ hc_lo hc_mem.2.le))
    have hf_β₁ : f β₁ = 0 := by dsimp only [f]; rw [hβ₁_zero, Complex.zero_re]
    have hf_1 : f 1 = (DirichletCharacter.LFunction χ₁ 1).re := by simp [f]
    rw [hf_β₁, hf_1, sub_zero] at hc_eq
    have h1_lo : (DirichletCharacter.LFunction χ₁ 1).re / (29 * L ^ 2) ≤ 1 - β₁ := by
      have hmul := (div_le_iff₀ (by linarith : 0 < 1 - β₁)).mp (hc_eq ▸ hc_bd)
      rw [div_le_iff₀ (by positivity)]; linarith
    have hlow := estermann_one_char_lower_bound hχ₁ hχ₁2 (h78_le.trans hβ₁_lo) hβ₁_lt
    rw [hβ₁_zero, mul_zero, Complex.zero_re] at hlow
    have h1_hi : 1 - β₁ < 5 * (DirichletCharacter.LFunction χ₁ 1).re := by
      have h1 : 1 / 2 ≤ (DirichletCharacter.LFunction χ₁ 1).re * (2 - β₁) ^ M₁ / (1 - β₁) := by
        dsimp only [B₁, M₁] at hlow ⊢; linarith
      have h2 := (le_div_iff₀ (by linarith : 0 < 1 - β₁)).mp h1
      have h3 : 2 * ((DirichletCharacter.LFunction χ₁ 1).re * (2 - β₁) ^ M₁) <
          2 * ((DirichletCharacter.LFunction χ₁ 1).re * (5 / 2)) := by
        have := hpow_lt β₁ hβ₁_lo hβ₁_lt
        gcongr
      linarith
    exact ⟨h1_lo, h1_hi⟩

end

#print axioms estermann_taylor_lower_bound_of_LSeries_nonneg
#print axioms estermann_taylor_half_lower_bound
#print axioms estermann_one_char_lower_bound
#print axioms two_sevenths_lt_log_four_thirds
#print axioms exp_three_quarters_lt_five_halves
#print axioms effective_hecke_real_zero_and_bracket

end ExactFlickerTheorem.RiemannHypothesis.Research.EstermannTaylorAndHeckeEngine
