module

public import RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UnitDiskRouchePrelims

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators

@[expose] public section

/-!
# Shared Preliminaries: Polynomial & Analytic Argument Principle and Rouché's Theorem

Provides the complex Argument Principle and Rouché's theorem on arbitrary disks `ball c R`:
1. `polyDiskZeroCount` and `analyticDiskZeroCount` (`∑ᶠ u ∈ ball c R, (analyticOrderAt f u).toNat`).
2. `poly_logDeriv_circleIntegral` and `analytic_logDeriv_circleIntegral`.
3. `rouche_circleIntegral_logDeriv_eq`, `rouche_poly_ball_zeroCount_eq`, and
   `rouche_analytic_ball_zeroCount_eq`.
-/

/-- Number of complex roots of `P : ℂ[X]` inside `ball c R`, counted with multiplicity. -/
noncomputable def polyDiskZeroCount (P : ℂ[X]) (c : ℂ) (R : ℝ) : ℕ :=
  (P.roots.filter (fun z : ℂ => z ∈ Metric.ball c R)).card

/-- Total zero multiplicity of `f` inside `ball c R`. -/
noncomputable def analyticDiskZeroCount (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℕ :=
  ∑ᶠ u : ℂ, if u ∈ Metric.ball c R then (analyticOrderAt f u).toNat else 0

private lemma logDeriv_poly_eq_sum_inv {P : ℂ[X]} (hP0 : P ≠ 0) {z : ℂ} (hz : P.eval z ≠ 0) :
    logDeriv (fun w : ℂ => P.eval w) z = (P.roots.map (fun r => (z - r)⁻¹)).sum := by
  have hspl := IsAlgClosed.splits P
  have hfac := hspl.eq_prod_roots
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hz_roots : ∀ r ∈ P.roots, z ≠ r := fun r hr h0 => hz (h0 ▸ (Polynomial.mem_roots hP0).mp hr)
  have hderiv : deriv (fun w : ℂ => P.eval w) z = P.derivative.eval z := by
    simp
  change deriv (fun w : ℂ => P.eval w) z / P.eval z = _
  rw [hderiv]
  clear hderiv
  induction h_roots : P.roots using Multiset.induction_on generalizing P with
  | empty =>
    rw [h_roots, Multiset.map_zero, Multiset.prod_zero, mul_one] at hfac
    rw [hfac, Polynomial.derivative_C, Polynomial.eval_zero, zero_div]; simp
  | @cons a t ih =>
    have ha_mem : a ∈ P.roots := h_roots ▸ Multiset.mem_cons_self a t
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (hz_roots a ha_mem)
    set Q : ℂ[X] := Polynomial.C P.leadingCoeff * (t.map (fun r => Polynomial.X - Polynomial.C r)).prod
    have hQ_ne : Q ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hlc)
      (Multiset.prod_ne_zero fun h0 => by
        obtain ⟨r, _, hr0⟩ := Multiset.mem_map.mp h0
        exact Polynomial.X_sub_C_ne_zero r hr0)
    have hP_eq : P = (Polynomial.X - Polynomial.C a) * Q := by
      nth_rw 1 [hfac]
      rw [h_roots]
      simp only [Multiset.map_cons, Multiset.prod_cons, Q]
      ring
    have hQz : Q.eval z ≠ 0 := fun h0 => hz (by rw [hP_eq, Polynomial.eval_mul, h0, mul_zero])
    have hQ_roots : Q.roots = t := by
      dsimp only [Q]
      rw [Polynomial.roots_C_mul _ hlc]
      clear hP_eq hQz ih hz hz_roots hfac h_roots ha_mem hza hQ_ne
      induction t using Multiset.induction_on with
      | empty => simp
      | cons b s ihs =>
        have hbs : (Polynomial.X - Polynomial.C b) * (s.map (fun r => Polynomial.X - Polynomial.C r)).prod ≠ 0 :=
          mul_ne_zero (Polynomial.X_sub_C_ne_zero b) (Multiset.prod_ne_zero fun h0 => by
            obtain ⟨r, _, hr0⟩ := Multiset.mem_map.mp h0
            exact Polynomial.X_sub_C_ne_zero r hr0)
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hbs, Polynomial.roots_X_sub_C, ihs]
        simp
    have hQ_ih := ih hQ_ne hQz (IsAlgClosed.splits Q) (IsAlgClosed.splits Q).eq_prod_roots
      (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
      (fun r hr => hz_roots r (h_roots ▸ Multiset.mem_cons_of_mem (hQ_roots ▸ hr))) hQ_roots
    have hP_ev : P.eval z = (z - a) * Q.eval z := by
      rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hP_der : P.derivative.eval z = Q.eval z + (z - a) * Q.derivative.eval z := by
      rw [hP_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add]
      congr 1
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hP_der, hP_ev, Multiset.map_cons, Multiset.sum_cons, ← hQ_ih]
    field_simp [hza, hQz]

private lemma circleIntegral_multiset_inv_sum {c : ℂ} {R : ℝ} (hR : 0 < R) :
    ∀ s : Multiset ℂ, (∀ r ∈ s, r ∉ Metric.sphere c R) →
      CircleIntegrable (fun z => (s.map (fun r => (z - r)⁻¹)).sum) c R ∧
      (∮ z in C(c, R), (s.map (fun r => (z - r)⁻¹)).sum) =
        (2 * Real.pi * Complex.I) * ((s.filter (fun r => r ∈ Metric.ball c R)).card : ℂ) := by
  intro s hs
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.filter_zero, Multiset.card_zero,
      Nat.cast_zero, mul_zero]
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty continuousOn_const (fun _ _ => differentiableAt_const 0)
  | @cons a t ih =>
    have ha_sph : a ∉ Metric.sphere c R := hs a (Multiset.mem_cons_self a t)
    have iht := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ha_int : CircleIntegrable (fun z => (z - a)⁻¹) c R :=
      circleIntegrable_sub_inv_iff.mpr (Or.inr (by rwa [abs_of_pos hR]))
    have hfun : (fun z => ((a ::ₘ t).map (fun r => (z - r)⁻¹)).sum) =
        fun z => (z - a)⁻¹ + (t.map (fun r => (z - r)⁻¹)).sum := by
      ext z; simp [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hfun ▸ ha_int.add iht.1, ?_⟩
    rw [hfun, circleIntegral.integral_add ha_int iht.1, iht.2]
    by_cases ha_ball : a ∈ Metric.ball c R
    · have ha_int_val : (∮ z in C(c, R), (z - a)⁻¹) = 2 * Real.pi * Complex.I :=
        circleIntegral.integral_sub_inv_of_mem_ball ha_ball
      rw [ha_int_val, Multiset.filter_cons_of_pos _ ha_ball, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      ring
    · have ha_not_cb : a ∉ Metric.closedBall c R := fun hcb => by
        rcases eq_or_lt_of_le (Metric.mem_closedBall.mp hcb) with h | h
        · exact ha_sph (Metric.mem_sphere.mpr h)
        · exact ha_ball (Metric.mem_ball.mpr h)
      have hdiff_cb : ContinuousOn (fun z : ℂ => (z - a)⁻¹) (Metric.closedBall c R) :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun z hz hza =>
          ha_not_cb (by
            have hzeq : z = a := sub_eq_zero.mp (by simpa using hza)
            exact hzeq ▸ hz)
      have hd_ball : ∀ z ∈ Metric.ball c R \ (∅ : Set ℂ), DifferentiableAt ℂ (fun w : ℂ => (w - a)⁻¹) z :=
        fun z hz => (differentiableAt_id.sub_const a).inv fun hza =>
          ha_ball (by
            have hzeq : z = a := sub_eq_zero.mp hza
            exact hzeq ▸ hz.1)
      have ha_int_val : (∮ z in C(c, R), (z - a)⁻¹) = 0 :=
        Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
          Set.countable_empty hdiff_cb hd_ball
      rw [ha_int_val, zero_add, Multiset.filter_cons_of_neg _ ha_ball]

/-- **Polynomial Argument Principle:** `(∮_{C(c, R)} P'/P) = 2πi * #roots(P, ball c R)`. -/
theorem poly_logDeriv_circleIntegral {P : ℂ[X]} (hP0 : P ≠ 0) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere c R, P.eval z ≠ 0) :
    (∮ z in C(c, R), logDeriv (fun w : ℂ => P.eval w) z) =
      (2 * Real.pi * Complex.I) * ((polyDiskZeroCount P c R : ℕ) : ℂ) := by
  have hrs : ∀ r ∈ P.roots, r ∉ Metric.sphere c R := fun r hr hsph_r =>
    hsph r hsph_r ((Polynomial.mem_roots hP0).mp hr)
  have heq : Set.EqOn (logDeriv (fun w : ℂ => P.eval w))
      (fun z => (P.roots.map (fun r => (z - r)⁻¹)).sum) (Metric.sphere c R) := fun z hz =>
    logDeriv_poly_eq_sum_inv hP0 (hsph z hz)
  rw [circleIntegral.integral_congr hR.le heq]
  exact (circleIntegral_multiset_inv_sum hR P.roots hrs).2

/-- **Rouché Circle-Integral Lemma:** If `f` and `g` are analytic on `ball c R'` (`0 < R < R'`)
    and `‖g z - f z‖ < ‖f z‖` on `sphere c R`, then `∮_{C(c, R)} logDeriv g = ∮_{C(c, R)} logDeriv f`. -/
theorem rouche_circleIntegral_logDeriv_eq {f g : ℂ → ℂ} {c : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hRR' : R < R')
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R')) (hg : AnalyticOnNhd ℂ g (Metric.ball c R'))
    (hbound : ∀ z ∈ Metric.sphere c R, ‖g z - f z‖ < ‖f z‖) :
    (∀ z ∈ Metric.sphere c R, f z ≠ 0 ∧ g z ≠ 0) ∧
    (∮ z in C(c, R), logDeriv g z) = (∮ z in C(c, R), logDeriv f z) := by
  have hnz : ∀ z ∈ Metric.sphere c R, f z ≠ 0 ∧ g z ≠ 0 := fun z hz => by
    have hb := hbound z hz
    have hf_pos : 0 < ‖f z‖ := lt_of_le_of_lt (norm_nonneg _) hb
    have hg_pos : 0 < ‖g z‖ := by
      have htri := norm_sub_norm_le (f z) (g z)
      rw [norm_sub_rev] at htri
      linarith
    exact ⟨norm_pos_iff.mp hf_pos, norm_pos_iff.mp hg_pos⟩
  have hslit : ∀ z ∈ Metric.sphere c R, g z / f z ∈ Complex.slitPlane := fun z hz => by
    have hfz := (hnz z hz).1
    have hnorm : ‖g z / f z - 1‖ < 1 := by
      rw [show g z / f z - 1 = (g z - f z) / f z by field_simp [hfz], norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hfz)).mpr (hbound z hz)
    have hre : 0 < (g z / f z).re := by
      have h1 := Complex.abs_re_le_norm (g z / f z - 1)
      have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hnorm)).1
      simp only [Complex.sub_re, Complex.one_re] at h2
      linarith
    exact Or.inl hre
  have hderiv : ∀ z ∈ Metric.sphere c R,
      HasDerivWithinAt (fun w => Complex.log (g w / f w)) (logDeriv g z - logDeriv f z)
        (Metric.sphere c R) z := fun z hz => by
    have hz_ball : z ∈ Metric.ball c R' := by
      rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hz; linarith
    have hfa := (hf z hz_ball).differentiableAt.hasDerivAt
    have hga := (hg z hz_ball).differentiableAt.hasDerivAt
    have hfz := (hnz z hz).1
    have hgz := (hnz z hz).2
    have hdiv : HasDerivAt (fun w => g w / f w)
        ((deriv g z * f z - g z * deriv f z) / f z ^ 2) z := by
      exact (hga.div hfa hfz).congr_deriv (by ring)
    have hclog : HasDerivWithinAt (fun w => Complex.log (g w / f w))
        (((deriv g z * f z - g z * deriv f z) / f z ^ 2) / (g z / f z)) (Metric.sphere c R) z :=
      (hdiv.clog (hslit z hz)).hasDerivWithinAt
    refine hclog.congr_deriv ?_
    change ((deriv g z * f z - g z * deriv f z) / f z ^ 2) / (g z / f z) =
      deriv g z / g z - deriv f z / f z
    field_simp [hfz, hgz]
  have hint_zero : (∮ z in C(c, R), (logDeriv g z - logDeriv f z)) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le hderiv
  have hcont_ld : ∀ (F : ℂ → ℂ), AnalyticOnNhd ℂ F (Metric.ball c R') →
      (∀ z ∈ Metric.sphere c R, F z ≠ 0) → CircleIntegrable (logDeriv F) c R := by
    intro F hF hF_nz
    have hF_diff : DifferentiableOn ℂ F (Metric.ball c R') := hF.differentiableOn
    have hF'_diff : DifferentiableOn ℂ (deriv F) (Metric.ball c R') := hF_diff.deriv Metric.isOpen_ball
    have hcont : ContinuousOn (logDeriv F) (Metric.sphere c R) := by
      intro z hz
      have hz_ball : z ∈ Metric.ball c R' := by
        rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hz; linarith
      exact ((hF'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).continuousAt.div
        (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).continuousAt
        (hF_nz z hz)).continuousWithinAt
    exact hcont.circleIntegrable hR.le
  have hint_g := hcont_ld g hg (fun z hz => (hnz z hz).2)
  have hint_f := hcont_ld f hf (fun z hz => (hnz z hz).1)
  refine ⟨hnz, ?_⟩
  rw [circleIntegral.integral_sub hint_g hint_f, sub_eq_zero] at hint_zero
  exact hint_zero

/-- **Polynomial Rouché Theorem:** If `‖Q(z) - P(z)‖ < ‖P(z)‖` on `sphere c R`, then `Q` and `P`
    have the exact same zero count (with multiplicity) inside `ball c R`. -/
theorem rouche_poly_ball_zeroCount_eq {P Q : ℂ[X]} (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖Q.eval z - P.eval z‖ < ‖P.eval z‖) :
    (∀ z ∈ Metric.sphere c R, P.eval z ≠ 0 ∧ Q.eval z ≠ 0) ∧
    polyDiskZeroCount Q c R = polyDiskZeroCount P c R := by
  have hP_an : AnalyticOnNhd ℂ (fun w : ℂ => P.eval w) (Metric.ball c (R + 1)) :=
    (analyticOnNhd_univ_iff_differentiable.mpr P.differentiable).mono (Set.subset_univ _)
  have hQ_an : AnalyticOnNhd ℂ (fun w : ℂ => Q.eval w) (Metric.ball c (R + 1)) :=
    (analyticOnNhd_univ_iff_differentiable.mpr Q.differentiable).mono (Set.subset_univ _)
  obtain ⟨hnz, hint_eq⟩ := rouche_circleIntegral_logDeriv_eq hR (by linarith : R < R + 1)
    hP_an hQ_an hbound
  refine ⟨hnz, ?_⟩
  rw [poly_logDeriv_circleIntegral hQ0 hR (fun z hz => (hnz z hz).2),
    poly_logDeriv_circleIntegral hP0 hR (fun z hz => (hnz z hz).1)] at hint_eq
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast mul_left_cancel₀ h2piI hint_eq

/-- **Analytic Argument Principle:** `(∮_{C(c, R)} logDeriv f) = 2πi * analyticDiskZeroCount f c R`. -/
theorem analytic_logDeriv_circleIntegral {f : ℂ → ℂ} {c : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hRR' : R < R')
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R'))
    (hf_ne : ∃ w ∈ Metric.ball c R', f w ≠ 0)
    (hsph : ∀ z ∈ Metric.sphere c R, f z ≠ 0) :
    (∮ z in C(c, R), logDeriv f z) =
      (2 * Real.pi * Complex.I) * ((analyticDiskZeroCount f c R : ℕ) : ℂ) := by
  set R'' : ℝ := (R + R') / 2
  have hRR'' : R < R'' := by dsimp only [R'']; linarith
  have hR''R' : R'' < R' := by dsimp only [R'']; linarith
  have hf_R'' : AnalyticOnNhd ℂ f (Metric.ball c R'') := hf.mono (Metric.ball_subset_ball hR''R'.le)
  have hf_cb : MeromorphicOn f (Metric.closedBall c R'') :=
    (hf.mono (Metric.closedBall_subset_ball hR''R')).meromorphicOn
  set D := MeromorphicOn.divisor f (Metric.ball c R'')
  have hD_fin : D.support.Finite := hf_cb.divisor_ball_support_finite
  have hord_nt : ∀ u : (Metric.ball c R''), meromorphicOrderAt f u ≠ ⊤ := fun ⟨u, hu⟩ => by
    obtain ⟨w, hw_mem, hw_ne⟩ := hf_ne
    have hord_w : analyticOrderAt f w ≠ ⊤ := by
      rw [(hf w hw_mem).analyticOrderAt_eq_zero.mpr hw_ne]; exact WithTop.coe_ne_top
    have hw_all : analyticOrderAt f u ≠ ⊤ :=
      hf.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c R').isPreconnected hw_mem
        (Metric.ball_subset_ball hR''R'.le hu) hord_w
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hw_all
    rw [(hf_R'' u hu).meromorphicOrderAt_eq, ← hm]
    simp
  obtain ⟨g, hg_an, hg_ne, hcodis⟩ := hf_R''.meromorphicOn.extract_zeros_poles hord_nt hD_fin
  set S : Finset ℂ := hD_fin.toFinset
  have hD_nn : ∀ u : ℂ, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_R'' u
  have h_finprod : ∀ z : ℂ, (∏ᶠ u, (fun w => w - u) ^ D u) z =
      ∏ u ∈ S, (z - u) ^ (D u).toNat := fun z => by
    have hsupp : (fun u => (fun w => w - u) ^ D u).mulSupport ⊆ S := by
      rw [Function.FactorizedRational.mulSupport]
      intro u hu; exact hD_fin.mem_toFinset.mpr hu
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_apply]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [Pi.pow_apply]
    exact (congrArg ((z - u) ^ ·) (Int.toNat_of_nonneg (hD_nn u)).symm).trans (zpow_natCast _ _)
  have h_eq_ball : ∀ z ∈ Metric.ball c R'',
      f z = (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z := fun z hz => by
    have hrhs_cont : ContinuousOn (fun w => (∏ u ∈ S, (w - u) ^ (D u).toNat) * g w)
        (Metric.ball c R'') :=
      ((continuous_finsetProd _ fun _ _ => (continuous_id.sub continuous_const).pow _).continuousOn).mul
        hg_an.continuousOn
    have hev : ∀ᶠ w in 𝓝[≠] z, f w = (∏ u ∈ S, (w - u) ^ (D u).toNat) * g w := by
      have h1 := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hcodis z hz
      filter_upwards [h1, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)] with w hw hw_mem
      have hww : f w = (∏ᶠ u, (fun x => x - u) ^ D u) w * g w := hw hw_mem
      rwa [h_finprod w] at hww
    exact tendsto_nhds_unique_of_eventuallyEq
      (((hf_R''.continuousOn z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left
        nhdsWithin_le_nhds)
      (((hrhs_cont z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left
        nhdsWithin_le_nhds) hev
  have hS_sph : ∀ u ∈ S, u ∉ Metric.sphere c R := fun u hu hus => by
    have hD0 : D u = 0 := by
      have hu_ball : u ∈ Metric.ball c R'' := by
        rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hus; linarith
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_R'' hu_ball,
        (hf_R'' u hu_ball).analyticOrderAt_eq_zero.mpr (hsph u hus)]; simp
    exact hD_fin.mem_toFinset.mp hu hD0
  let P : ℂ[X] := ∏ u ∈ S, (Polynomial.X - Polynomial.C u) ^ (D u).toNat
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero u)
  have h_ld_eq : Set.EqOn (logDeriv f) (fun z => logDeriv (fun w => P.eval w) z + logDeriv g z)
      (Metric.sphere c R) := fun z hz => by
    have hz_ball : z ∈ Metric.ball c R'' := by
      rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hz; linarith
    have hev : f =ᶠ[𝓝 z] (fun w => P.eval w * g w) := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_ball) fun w hw => ?_
      rw [h_eq_ball w hw]
      congr 1
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun u _ => by simp
    have hf_nz : f z ≠ 0 := hsph z hz
    have hg_nz : g z ≠ 0 := hg_ne ⟨z, hz_ball⟩
    have hP_nz : P.eval z ≠ 0 := fun h0 => by
      have h1 := h_eq_ball z hz_ball
      have hP_ev : P.eval z = ∏ u ∈ S, (z - u) ^ (D u).toNat := by
        rw [Polynomial.eval_prod]; refine Finset.prod_congr rfl fun u _ => by simp
      rw [← hP_ev, h0, zero_mul] at h1
      exact hf_nz h1
    exact (logDeriv_congr_nhds hev).eq_of_nhds.trans
      (logDeriv_mul z hP_nz hg_nz P.differentiable.differentiableAt (hg_an z hz_ball).differentiableAt)
  have hg_cont : ContinuousOn (logDeriv g) (Metric.sphere c R) := by
    have hg_diff : DifferentiableOn ℂ g (Metric.ball c R'') := hg_an.differentiableOn
    have hg'_diff : DifferentiableOn ℂ (deriv g) (Metric.ball c R'') := hg_diff.deriv Metric.isOpen_ball
    intro z hz
    have hz_ball : z ∈ Metric.ball c R'' := by
      rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hz; linarith
    exact ((hg'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).continuousAt.div
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).continuousAt
      (hg_ne ⟨z, hz_ball⟩)).continuousWithinAt
  have hg_int : (∮ z in C(c, R), logDeriv g z) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty ?_ ?_
    · have hg_diff : DifferentiableOn ℂ g (Metric.ball c R'') := hg_an.differentiableOn
      have hg'_diff : DifferentiableOn ℂ (deriv g) (Metric.ball c R'') := hg_diff.deriv Metric.isOpen_ball
      intro z hz
      have hz_ball : z ∈ Metric.ball c R'' := Metric.closedBall_subset_ball hRR'' hz
      exact ((hg'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).continuousAt.div
        (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).continuousAt
        (hg_ne ⟨z, hz_ball⟩)).continuousWithinAt
    · intro z hz
      have hz_ball : z ∈ Metric.ball c R'' := Metric.ball_subset_ball hRR''.le hz.1
      have hg_diff : DifferentiableOn ℂ g (Metric.ball c R'') := hg_an.differentiableOn
      have hg'_diff : DifferentiableOn ℂ (deriv g) (Metric.ball c R'') := hg_diff.deriv Metric.isOpen_ball
      exact (hg'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).div
        (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)) (hg_ne ⟨z, hz_ball⟩)
  have hP_sph : ∀ z ∈ Metric.sphere c R, P.eval z ≠ 0 := fun z hz h0 => by
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨u, hu, hu0⟩ := h0
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hu0
    exact hS_sph u hu (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hu0) ▸ hz)
  have hP_int_ci : CircleIntegrable (logDeriv (fun w : ℂ => P.eval w)) c R := by
    have hcont : ContinuousOn (logDeriv (fun w : ℂ => P.eval w)) (Metric.sphere c R) := fun z hz => by
      have hd1 : ContinuousAt (deriv (fun w : ℂ => P.eval w)) z := by
        have : (deriv (fun w : ℂ => P.eval w)) = fun w => P.derivative.eval w :=
          funext fun w => (P.hasDerivAt w).deriv
        rw [this]; exact P.derivative.continuous.continuousAt
      exact (hd1.div P.continuous.continuousAt (hP_sph z hz)).continuousWithinAt
    exact hcont.circleIntegrable hR.le
  rw [circleIntegral.integral_congr hR.le h_ld_eq,
    circleIntegral.integral_add hP_int_ci (hg_cont.circleIntegrable hR.le), hg_int, add_zero,
    poly_logDeriv_circleIntegral hP_ne hR hP_sph]
  have hP_roots : P.roots = ∑ u ∈ S, Multiset.replicate (D u).toNat u := by
    dsimp only [P]
    clear h_ld_eq hg_int hP_int_ci hP_sph hP_ne h_eq_ball h_finprod
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_ne : (Polynomial.X - Polynomial.C a) ^ (D a).toNat ≠ 0 :=
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)
      have hs_ne : (∏ u ∈ s, (Polynomial.X - Polynomial.C u) ^ (D u).toNat) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero u)
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Polynomial.roots_mul (mul_ne_zero ha_ne hs_ne), Polynomial.roots_pow,
        Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, ih]
  have hsupp_fin : (fun u : ℂ => if u ∈ Metric.ball c R then (analyticOrderAt f u).toNat else 0).support ⊆ S := by
    intro u hu
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hu
    obtain ⟨hu_b, hord_ne⟩ := hu
    have hu_r'' : u ∈ Metric.ball c R'' := Metric.ball_subset_ball hRR''.le hu_b
    have hD0 : D u ≠ 0 := fun h0 => by
      have hnt := hord_nt ⟨u, hu_r''⟩
      rw [(hf_R'' u hu_r'').meromorphicOrderAt_eq] at hnt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_R'' hu_r'', ← hm] at h0
      rw [← hm] at hord_ne
      simp only [ENat.map_natCast, WithTop.untop₀_coe, Int.natCast_eq_zero] at h0
      exact hord_ne (by simp [h0])
    exact hD_fin.mem_toFinset.mpr hD0
  have hcard_sum : ((∑ u ∈ S, Multiset.replicate (D u).toNat u).filter (· ∈ Metric.ball c R)).card =
      ∑ u ∈ S, if u ∈ Metric.ball c R then (D u).toNat else 0 := by
    clear hP_roots h_ld_eq hg_int hP_int_ci hP_sph hP_ne h_eq_ball h_finprod hsupp_fin
    have hrep_filter : ∀ (n : ℕ) (a : ℂ),
        ((Multiset.replicate n a).filter (· ∈ Metric.ball c R)).card =
          if a ∈ Metric.ball c R then n else 0 := fun n a => by
      induction n with
      | zero => simp
      | succ n ihn =>
        by_cases ha : a ∈ Metric.ball c R
        · rw [Multiset.replicate_succ, Multiset.filter_cons_of_pos _ ha, Multiset.card_cons, ihn]
          simp [ha]
        · rw [Multiset.replicate_succ, Multiset.filter_cons_of_neg _ ha, ihn]
          simp [ha]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, Multiset.card_add, ih,
        hrep_filter]
  have hnat_eq : polyDiskZeroCount P c R = analyticDiskZeroCount f c R := by
    unfold polyDiskZeroCount analyticDiskZeroCount
    rw [hP_roots, hcard_sum]
    symm
    rw [finsum_eq_sum_of_support_subset (fun u : ℂ => if u ∈ Metric.ball c R then (analyticOrderAt f u).toNat else 0) hsupp_fin]
    symm
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ Metric.ball c R
    · simp only [hu, ↓reduceIte]
      have hu_r'' : u ∈ Metric.ball c R'' := Metric.ball_subset_ball hRR''.le hu
      have hnt := hord_nt ⟨u, hu_r''⟩
      rw [(hf_R'' u hu_r'').meromorphicOrderAt_eq] at hnt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf_R'' hu_r'', ← hm]
      simp
    · simp [hu]
  rw [hnat_eq]

/-- **Analytic Rouché Theorem:** If `f` and `g` are analytic on `ball c R'` (`0 < R < R'`),
    `f` is non-zero somewhere in `ball c R'`, and `‖g z - f z‖ < ‖f z‖` on `sphere c R`, then
    `analyticDiskZeroCount g c R = analyticDiskZeroCount f c R`. -/
theorem rouche_analytic_ball_zeroCount_eq {f g : ℂ → ℂ} {c : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hRR' : R < R')
    (hf : AnalyticOnNhd ℂ f (Metric.ball c R')) (hg : AnalyticOnNhd ℂ g (Metric.ball c R'))
    (hf_ne : ∃ w ∈ Metric.ball c R', f w ≠ 0)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖g z - f z‖ < ‖f z‖) :
    (∀ z ∈ Metric.sphere c R, f z ≠ 0 ∧ g z ≠ 0) ∧
    analyticDiskZeroCount g c R = analyticDiskZeroCount f c R := by
  obtain ⟨hnz, hint_eq⟩ := rouche_circleIntegral_logDeriv_eq hR hRR' hf hg hbound
  have hg_ne : ∃ w ∈ Metric.ball c R', g w ≠ 0 := by
    refine ⟨c + (R : ℂ), ?_, (hnz (c + (R : ℂ)) ?_).2⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR]; exact hRR'
    · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR]
  rw [analytic_logDeriv_circleIntegral hR hRR' hg hg_ne (fun z hz => (hnz z hz).2),
    analytic_logDeriv_circleIntegral hR hRR' hf hf_ne (fun z hz => (hnz z hz).1)] at hint_eq
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact ⟨hnz, by exact_mod_cast mul_left_cancel₀ h2piI hint_eq⟩

end

#print axioms poly_logDeriv_circleIntegral
#print axioms rouche_circleIntegral_logDeriv_eq
#print axioms rouche_poly_ball_zeroCount_eq
#print axioms analytic_logDeriv_circleIntegral
#print axioms rouche_analytic_ball_zeroCount_eq

end ExactFlickerTheorem.RiemannHypothesis.Research.UnitDiskRouchePrelims
