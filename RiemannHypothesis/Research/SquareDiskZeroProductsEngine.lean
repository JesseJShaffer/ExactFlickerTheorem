module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SquareDiskZeroProductsEngine

open Complex Filter Set Topology Metric Polynomial
open scoped Classical

@[expose] public section

private theorem extract_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (u : ℂ) : ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g u ≠ 0 ∧
      ∀ z, f z = (z - u)^m * g z := by
  obtain ⟨p, hp⟩ := hf.analyticAt u
  have hp0 : p ≠ 0 := by
    intro h
    have heq := (analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
      (analyticOnNhd_const (v := (0 : ℂ))) (hp.locally_zero_iff.mpr h)
    exact hf0 (congrFun heq 0)
  refine ⟨p.order, _, ?_, hp.iterate_dslope_fslope_ne_zero hp0, hp.eq_pow_order_mul_iterate_dslope⟩
  suffices hd : ∀ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g →
      Differentiable ℂ ((Function.swap dslope u)^[m] g) from hd _ _ hf
  intro m
  induction m with
  | zero => exact fun _ hg => hg
  | succ m ih =>
    intro g hg
    rw [Function.iterate_succ_apply]
    exact ih _ (fun z => ((hg.analyticAt z).dslope u).differentiableAt)

private theorem finite_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (R : ℝ) : {z ∈ closedBall (0 : ℂ) R | f z = 0}.Finite := by
  by_contra hinf
  obtain ⟨u, _, hu⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall (0 : ℂ) R) (sep_subset _ _)
  have hfreq : ∃ᶠ z in 𝓝[≠] u, f z = 0 := by
    exact (accPt_iff_frequently_nhdsNE.mp hu).mono fun _ hz => hz.2
  have heq := (analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_frequently_eq
    (analyticOnNhd_const (v := (0 : ℂ))) hfreq
  exact hf0 (congrFun heq 0)

private theorem strip_set (s : Finset ℂ) {R : ℝ}
    (haddr : ∀ z ∈ s, z.im = 0 ∧ z ≠ 0 ∧ ‖z‖ ≤ R)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) :
    ∃ (P : ℝ[X]) (g : ℂ → ℂ), Differentiable ℂ g ∧
      P.coeff 0 = 1 ∧ (∀ z : ℂ, aeval z P = 0 → z.im = 0) ∧
      (∀ z ∈ s, g z ≠ 0) ∧ (∀ z, f z = aeval z P * g z) ∧
      ∀ z : ℂ, 2*R ≤ ‖z‖ → 1 ≤ ‖aeval z P‖ := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨1, f, hf, by simp, by simp, by simp, by simp, by simp⟩
  | @insert u s hu ih =>
    obtain ⟨him, hne, hR⟩ := haddr u (Finset.mem_insert_self _ _)
    obtain ⟨m, g, hg, hgu, hfg⟩ := extract_one hf hf0 u
    have hg0 : g 0 ≠ 0 := fun h => hf0 (by rw [hfg, h, mul_zero])
    obtain ⟨Q, v, hv, hcoeff, hroots, hvS, hgv, hbound⟩ :=
      ih (fun z hz => haddr z (Finset.mem_insert_of_mem hz)) g hg hg0
    let c := -u.re
    have hc : (c : ℂ) = -u := by apply Complex.ext <;> simp [c, him]
    have hc0 : c ≠ 0 := fun h => hne (by simpa [h] using hc.symm)
    let A : ℝ[X] := 1 + C c⁻¹ * X
    have heval (z : ℂ) : aeval z A = 1 + (c : ℂ)⁻¹ * z := by simp [A]
    have hscale (z : ℂ) : aeval z A * c = z - u := by
      rw [heval]; field_simp [Complex.ofReal_ne_zero.mpr hc0]; rw [hc]; ring
    refine ⟨A^m*Q, fun z => (c : ℂ)^m*v z, (differentiable_const _).mul hv, ?_, ?_, ?_, ?_, ?_⟩
    · rw [coeff_zero_eq_eval_zero]
      simp [A, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero Q, hcoeff]
    · intro z hz
      rw [map_mul, map_pow] at hz
      rcases mul_eq_zero.mp hz with h | h
      · have hz' := hscale z
        rw [eq_zero_of_pow_eq_zero h, zero_mul] at hz'
        rwa [sub_eq_zero.mp hz'.symm]
      · exact hroots _ h
    · intro z hz
      refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc0)) ?_
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact fun h => hgu (by rw [hgv, h, mul_zero])
      · exact hvS _ h
    · intro z
      rw [hfg, hgv, map_mul, map_pow, ← hscale, mul_pow]; ring
    · intro z hz
      rw [map_mul, map_pow, norm_mul, norm_pow]
      apply one_le_mul_of_one_le_of_one_le _ (hbound z hz)
      apply one_le_pow₀
      have h := norm_sub_norm_le z u
      rw [← hscale, norm_mul, hc, norm_neg] at h
      by_contra! hlt
      nlinarith [mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hne)]

/-- Peel the zeros through radius R. The normalized polynomial has real roots, and its
    analytic logarithmic error is bounded using the original function at radius 2R. -/
theorem exists_disk_zero_polynomial {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 = 1) {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hloc : ∀ z ∈ closedBall (0 : ℂ) R, f z = 0 → z.im = 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) (2*R), ‖f z‖ ≤ Real.exp B) :
    ∃ (P : ℝ[X]) (L : ℂ → ℂ), P.coeff 0 = 1 ∧
      (∀ z : ℂ, aeval z P = 0 → z.im = 0) ∧
      ∀ z ∈ ball (0 : ℂ) R, f z = aeval z P * Complex.exp (L z) ∧
        ‖L z‖ ≤ 2*B*‖z‖/(R-‖z‖) := by
  have h0 : f 0 ≠ 0 := by simp [hf0]
  let zeros := (finite_zeros hf h0 R).toFinset
  obtain ⟨P, g, hg, hc, hrts, hgz, hfg, hp⟩ := strip_set zeros (R := R) (by
    intro z hz
    obtain ⟨hzR, hz0⟩ := (finite_zeros hf h0 R).mem_toFinset.mp hz
    exact ⟨hloc z hzR hz0, fun e => h0 (e ▸ hz0), mem_closedBall_zero_iff.mp hzR⟩) f hf h0
  have hg0 : g 0 = 1 := by
    have heq := hfg 0
    simpa [hf0, ← coeff_zero_eq_aeval_zero', hc] using heq.symm
  have hnz (z : ℂ) (hz : z ∈ ball 0 R) : g z ≠ 0 := by
    intro hzero
    have hfz : f z = 0 := by rw [hfg, hzero, mul_zero]
    exact hgz z ((finite_zeros hf h0 R).mem_toFinset.mpr ⟨ball_subset_closedBall hz, hfz⟩) hzero
  have hg_bound (z : ℂ) (hz : z ∈ ball 0 R) : ‖g z‖ ≤ Real.exp B := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (f := g) (U := ball 0 (2*R)) ⟨hg.differentiableOn, hg.continuous.continuousOn⟩
    · intro w hw
      rw [frontier_ball 0 (by positivity : 2*R ≠ 0)] at hw
      have hle := hbound w hw
      rw [hfg, norm_mul] at hle
      exact (le_mul_of_one_le_left (norm_nonneg _) (hp w (mem_sphere_zero_iff_norm.mp hw).ge)).trans hle
    · exact subset_closure (ball_subset_ball (by linarith : R ≤ 2*R) hz)
  have hlog := ((hg.differentiableOn (s := ball 0 R)).deriv isOpen_ball).div hg.differentiableOn hnz
  obtain ⟨L, hL0, hdL⟩ := hlog.isExactOn_ball.with_val_at 0 0
  have he (z : ℂ) (hz : z ∈ ball 0 R) : g z = Complex.exp (L z) := by
    let v := fun w => g w * Complex.exp (-L w)
    have hdv (w : ℂ) (hw : w ∈ ball 0 R) : HasDerivAt v 0 w := by
      convert (hg w).hasDerivAt.mul (hdL w hw).neg.cexp using 1
      simp only [Pi.div_apply]
      field_simp [hnz w hw]; ring
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
      (fun w hw => (hdv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hdv w hw).deriv) hz (mem_ball_self hR)
    have hv : g z * Complex.exp (-L z) = 1 := by simpa [v, hg0, hL0] using hconst
    have := congrArg (· * Complex.exp (L z)) hv
    simpa [mul_assoc, ← Complex.exp_add] using this
  refine ⟨P, L, hc, hrts, fun z hz => ⟨by rw [hfg, he z hz], ?_⟩⟩
  apply Complex.borelCaratheodory_zero hB
    (fun w hw => (hdL w hw).differentiableAt.differentiableWithinAt) _ hR hz hL0
  intro w hw
  have h := hg_bound w hw
  rw [he w hw, Complex.norm_exp, Real.exp_le_exp] at h
  exact h

/-- Arbitrarily small exponential type on selected circles suffices for a
    polynomial approximation with only real zeros, uniformly on the unit ball. -/
theorem exists_real_polynomial_limit {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 = 1) (hloc : ∀ z, f z = 0 → z.im = 0)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧
      ∀ z ∈ sphere (0 : ℂ) (2*R), ‖f z‖ ≤ Real.exp (ε*R)) :
    ∃ P : ℕ → ℝ[X], (∀ k, (P k).coeff 0 = 1) ∧
      (∀ k (z : ℂ), aeval z (P k) = 0 → z.im = 0) ∧
      TendstoUniformlyOn (fun k (z : ℂ) => aeval z (P k)) f atTop (ball 0 1) := by
  have hrow (k : ℕ) : ∃ P : ℝ[X], P.coeff 0 = 1 ∧
      (∀ z : ℂ, aeval z P = 0 → z.im = 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖aeval z P - f z‖ ≤ 2*‖f z‖*(1/((k:ℝ)+1)) := by
    let t : ℝ := 1 / ((k : ℝ) + 1)
    have ht : 0 < t := by dsimp [t]; positivity
    obtain ⟨R, hR, hB⟩ := hgrowth (t/4) (by positivity)
    obtain ⟨P, L, hc, hrts, hfac⟩ := exists_disk_zero_polynomial hf hf0
      (by linarith : 0 < R) (mul_pos (by positivity : 0 < t/4) (by linarith : 0 < R))
      (fun z _ hz => hloc z hz) hB
    refine ⟨P, hc, hrts, fun z hz => ?_⟩
    have hz1 := mem_ball_zero_iff.mp hz
    obtain ⟨he, hnorm⟩ := hfac z (mem_ball_zero_iff.mpr (by linarith))
    have hLt : ‖L z‖ ≤ t := by
      apply hnorm.trans
      rw [div_le_iff₀ (by linarith)]
      calc 2*(t/4*R)*‖z‖ ≤ 2*(t/4*R)*1 := by gcongr
        _ ≤ t*(R-‖z‖) := by nlinarith [mul_nonneg ht.le (show 0 ≤ R/2-‖z‖ by linarith)]
    have hsmall : ‖-L z‖ ≤ 1 := by
      rw [norm_neg]; apply hLt.trans; dsimp [t]; rw [div_le_one (by positivity : 0 < (k:ℝ)+1)]; simp
    have hsub : aeval z P - f z = f z * (Complex.exp (-L z) - 1) := by
      rw [he, mul_sub, mul_assoc, ← Complex.exp_add]; simp
    rw [hsub, norm_mul]
    have hterm := Complex.norm_exp_sub_one_le hsmall
    rw [norm_neg] at hterm
    change _ ≤ 2 * ‖f z‖ * t
    nlinarith [mul_le_mul_of_nonneg_left (hterm.trans (by linarith : 2*‖L z‖ ≤ 2*t)) (norm_nonneg (f z))]
  choose P hc hr hp using hrow
  refine ⟨P, hc, hr, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  intro ε hε
  have hlim : Tendsto (fun k : ℕ => 2*C*(1/((k:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2*C)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually_lt_const hε] with k hk z hz
  rw [dist_comm, dist_eq_norm]
  apply lt_of_le_of_lt (hp k z hz) (lt_of_le_of_lt _ hk)
  gcongr
  exact hC z (ball_subset_closedBall hz)

end

#print axioms exists_disk_zero_polynomial
#print axioms exists_real_polynomial_limit

end ExactFlickerTheorem.RiemannHypothesis.Research.SquareDiskZeroProductsEngine
