module

public import RiemannHypothesis.Research.UnitDiskRoucheAndConjugateRootsPrelims
public import RiemannHypothesis.Research.FallingWeightDiskEngine
public import RiemannHypothesis.Research.RealZeroJensenTransferEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.NonrealSupremumLimitPrelims

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaHurwitzJensenRHAndGRHBridge PolarDerivAndSzegoEngine
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open FallingWeightDiskEngine RealZeroJensenTransferEngine
open UnitDiskRouchePrelims UnitDiskRoucheAndConjugateRootsPrelims

@[expose] public section

/-!
# Supremum Attainment `sup_d b(d, n) = ν_n` via Hurwitz & Rouché (`GRH59a`)

Proves `nonrealRootCount_sup_eq_limit`: when `H_{d,n}(z) = jensenPoly γ d n (z/d)` converges
locally uniformly on `ℂ` to `f(z) = jensenLimitFn (fun k => γ(n+k)) z`, and `b(d, n) ≤ ν`
where `ν` is the total conjugate multiplicity of a finite UHP zero set `S` of `f`,
`nonrealRootCount (jensenPoly γ d n) = ν` for all sufficiently large `d`.
-/

private lemma poly_analyticDiskZeroCount_eq {P : ℂ[X]} (hP : P ≠ 0) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsph : ∀ z ∈ Metric.sphere c r, P.eval z ≠ 0) :
    analyticDiskZeroCount (fun w : ℂ => P.eval w) c r = polyDiskZeroCount P c r := by
  have han : AnalyticOnNhd ℂ (fun w : ℂ => P.eval w) (Metric.ball c (r + 1)) := fun w _ =>
    P.differentiable.analyticAt w
  have hne : ∃ w ∈ Metric.ball c (r + 1), P.eval w ≠ 0 := by
    refine ⟨c + (r : ℂ), ?_, hsph _ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]; linarith
    · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
  have h1 := analytic_logDeriv_circleIntegral hr (by linarith : r < r + 1) han hne hsph
  have h2 := poly_logDeriv_circleIntegral hP hr hsph
  rw [h1] at h2
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast (mul_left_cancel₀ h2piI h2)

/-- **Supremum Attainment `sup_d b(d, n) = ν_n`:**
    Given `γ` (`∀ k, γ k ≠ 0`) whose shifted generating function `f = jensenLimitFn (fun k => γ(n+k))`
    has summable Taylor majorant on every disk `ball 0 R`, if `S` is a finite set of UHP zeros of `f`
    with total conjugate multiplicity `ν = 2 * ∑ z ∈ S, (analyticOrderAt f z).toNat` and
    `∀ d, nonrealRootCount (jensenPoly γ d n) ≤ ν`, then `b(d, n) = ν` for all sufficiently large `d`. -/
theorem nonrealRootCount_sup_eq_limit {γ : ℕ → ℝ} (hγ : ∀ k : ℕ, γ k ≠ 0) (n : ℕ)
    (hsum : ∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |γ (n + k)| * R ^ k / (Nat.factorial k : ℝ)))
    (S : Finset ℂ) (hS_zero : ∀ z ∈ S, jensenLimitFn (fun k => γ (n + k)) z = 0)
    (hS_im : ∀ z ∈ S, 0 < z.im)
    (hupper : ∀ d : ℕ, nonrealRootCount (jensenPoly γ d n) ≤
      2 * ∑ z ∈ S, (analyticOrderAt (jensenLimitFn (fun k => γ (n + k))) z).toNat) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      nonrealRootCount (jensenPoly γ d n) =
        2 * ∑ z ∈ S, (analyticOrderAt (jensenLimitFn (fun k => γ (n + k))) z).toNat := by
  let f : ℂ → ℂ := jensenLimitFn (fun k => γ (n + k))
  let ν : ℕ := 2 * ∑ z ∈ S, (analyticOrderAt f z).toNat
  have hf_diff : Differentiable ℂ f :=
    (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hsum).1
  have hf0 : f 0 ≠ 0 := by
    have h0 : f 0 = (γ n : ℂ) := by
      dsimp only [f]; unfold jensenLimitFn
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; simp [hk]
    rw [h0]; exact Complex.ofReal_ne_zero.mpr (hγ n)
  have hf_an : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_univ_iff_differentiable.mpr hf_diff
  have hiso : ∀ z ∈ S, ∃ δ > 0, δ ≤ z.im / 2 ∧
      (∀ w ∈ S, w ≠ z → δ ≤ ‖z - w‖ / 3) ∧
      (∀ w ∈ Metric.ball z (2 * δ), w ≠ z → f w ≠ 0) := by
    intro z hz
    have h_iso := (hf_an z (Set.mem_univ z)).eventually_eq_zero_or_eventually_ne_zero
    have hne : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := h_iso.resolve_left fun h0 =>
      hf0 (hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z) h0 (Set.mem_univ 0))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    obtain ⟨ε, hε_pos, hε⟩ := hne
    let S' := S.erase z
    have hsep_ex : ∃ d_sep > 0, ∀ w ∈ S, w ≠ z → d_sep ≤ ‖z - w‖ / 3 := by
      by_cases hS' : S'.Nonempty
      · obtain ⟨w₀, hw₀, hw₀_min⟩ := S'.exists_min_image (fun w => ‖z - w‖ / 3) hS'
        refine ⟨‖z - w₀‖ / 3, ?_, fun w hw hne' => hw₀_min w (Finset.mem_erase.mpr ⟨hne', hw⟩)⟩
        have hne0 : z - w₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hw₀).1.symm
        exact div_pos (norm_pos_iff.mpr hne0) (by norm_num)
      · exact ⟨1, one_pos, fun w hw hne' => by
          have hm : w ∈ S' := Finset.mem_erase.mpr ⟨hne', hw⟩
          rw [Finset.not_nonempty_iff_eq_empty.mp hS'] at hm
          exact absurd hm (Finset.notMem_empty _)⟩
    obtain ⟨d_sep, hd_pos, hd_sep⟩ := hsep_ex
    refine ⟨min (ε / 4) (min (z.im / 2) d_sep), lt_min (by positivity) (lt_min (half_pos (hS_im z hz)) hd_pos),
      (min_le_right _ _).trans (min_le_left _ _),
      fun w hw hne' => (min_le_right _ _).trans ((min_le_right _ _).trans (hd_sep w hw hne')),
      fun w hw hne' => hε (lt_of_lt_of_le (by simpa [Metric.mem_ball] using hw) (by
        have h1 : min (ε / 4) (min (z.im / 2) d_sep) ≤ ε / 4 := min_le_left _ _
        linarith)) hne'⟩
  choose δ hδ_pos hδ_im hδ_sep hδ_nz using hiso
  have hunif : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun (d : ℕ) (z : ℂ) =>
        Polynomial.aeval z ((jensenPoly γ d n).comp (Polynomial.C (d : ℝ)⁻¹ * Polynomial.X)))
        f atTop (Metric.closedBall 0 R) := by
    intro R hR
    have hcomp_eq : (fun (d : ℕ) (z : ℂ) =>
        Polynomial.aeval z ((jensenPoly γ d n).comp (Polynomial.C (d : ℝ)⁻¹ * Polynomial.X))) =
        (fun (d : ℕ) (z : ℂ) => Polynomial.aeval (z / (d : ℂ)) (jensenPoly (fun k => γ (n + k)) d 0)) := by
      funext d z
      have hj : jensenPoly γ d n = jensenPoly (fun k => γ (n + k)) d 0 := by
        ext k; simp [MaloSchurInterlacingAndHigherTuranRow0Engine.jensenPoly_coeff]
      rw [hj, Polynomial.aeval_comp, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_eq_div]
    rw [hcomp_eq]
    exact (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hsum).2.1 R hR
  let δ₀ : ℂ → ℝ := fun z => if hz : z ∈ S then δ z hz else 1
  have hδ₀_pos : ∀ z, 0 < δ₀ z := fun z => by
    by_cases hz : z ∈ S
    · simp only [δ₀, hz, ↓reduceDIte]; exact hδ_pos z hz
    · simp only [δ₀, hz, ↓reduceDIte]; exact one_pos
  have hδ₀_eq : ∀ z (hz : z ∈ S), δ₀ z = δ z hz := fun z hz => by simp only [δ₀, hz, ↓reduceDIte]
  let R₀ : ℝ := 1 + ∑ w ∈ S, (‖w‖ + δ₀ w)
  have hR₀_pos : 0 < R₀ := by
    have hs : 0 ≤ ∑ w ∈ S, (‖w‖ + δ₀ w) :=
      Finset.sum_nonneg fun w _ => add_nonneg (norm_nonneg w) (hδ₀_pos w).le
    linarith
  have hsub_ball : ∀ z ∈ S, Metric.closedBall z (δ₀ z) ⊆ Metric.closedBall (0 : ℂ) R₀ := by
    intro z hz w hw
    have hwd : ‖w - z‖ ≤ δ₀ z := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hsum_le : ‖z‖ + δ₀ z ≤ ∑ u ∈ S, (‖u‖ + δ₀ u) :=
      Finset.single_le_sum (fun u _ => add_nonneg (norm_nonneg u) (hδ₀_pos u).le) hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R₀ := by linarith
  have hrouche_z : ∀ z ∈ S, ∀ᶠ d in atTop,
      let H_d := (jensenPoly γ d n).comp (Polynomial.C (d : ℝ)⁻¹ * Polynomial.X)
      (H_d.map Complex.ofRealHom ≠ 0) ∧
      polyDiskZeroCount (H_d.map Complex.ofRealHom) z (δ₀ z) = (analyticOrderAt f z).toNat := by
    intro z hz
    have hδ_eq := hδ₀_eq z hz
    have hsph_nz : ∀ w ∈ Metric.sphere z (δ₀ z), f w ≠ 0 := fun w hw => by
      rw [hδ_eq] at hw
      exact hδ_nz z hz w (Metric.mem_ball.mpr (by rw [Metric.mem_sphere.mp hw]; linarith [hδ_pos z hz]))
        (fun h0 => by rw [h0, Metric.mem_sphere, dist_self] at hw; linarith [hδ_pos z hz])
    have hs_ne : (Metric.sphere z (δ₀ z)).Nonempty := ⟨z + (δ₀ z : ℂ), by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hδ₀_pos z)]⟩
    obtain ⟨ζ, hζ_mem, hζ_min⟩ := (isCompact_sphere z (δ₀ z)).exists_isMinOn hs_ne
      hf_diff.continuous.norm.continuousOn
    set m : ℝ := ‖f ζ‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hsph_nz ζ hζ_mem)
    have hunif_lim := (Metric.tendstoUniformlyOn_iff.mp (hunif R₀ hR₀_pos)) m hm_pos
    filter_upwards [hunif_lim, Filter.eventually_ge_atTop 1] with d hd_unif hd1
    dsimp only
    let H_d := (jensenPoly γ d n).comp (Polynomial.C (d : ℝ)⁻¹ * Polynomial.X)
    have hbound : ∀ w ∈ Metric.sphere z (δ₀ z),
        ‖((H_d.map Complex.ofRealHom).eval w) - f w‖ < ‖f w‖ := fun w hw => by
      have hw_cb : w ∈ Metric.closedBall (0 : ℂ) R₀ := hsub_ball z hz (Metric.sphere_subset_closedBall hw)
      have hdist := hd_unif w hw_cb
      have hmap_alg : Complex.ofRealHom = algebraMap ℝ ℂ := by ext; simp
      rw [dist_comm, dist_eq_norm] at hdist
      rw [Polynomial.eval_map, hmap_alg, ← Polynomial.aeval_def]
      exact lt_of_lt_of_le hdist (hζ_min hw)
    have hHd_ne : H_d.map Complex.ofRealHom ≠ 0 := fun h0 => by
      have hb := hbound ζ hζ_mem
      rw [h0, Polynomial.eval_zero, zero_sub, norm_neg] at hb
      exact lt_irrefl _ hb
    have han_eq := rouche_analytic_ball_zeroCount_eq (hδ₀_pos z) (by linarith [hδ₀_pos z] : δ₀ z < 2 * δ₀ z)
      (fun w _ => hf_diff.analyticAt w) (fun w _ => (H_d.map Complex.ofRealHom).differentiable.analyticAt w)
      ⟨z + (δ₀ z : ℂ), Metric.mem_ball.mpr (by rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hδ₀_pos z)]; linarith [hδ₀_pos z]),
        hsph_nz _ (by rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (hδ₀_pos z)])⟩ hbound
    have hpoly_eq := poly_analyticDiskZeroCount_eq hHd_ne (hδ₀_pos z) (fun w hw => (han_eq.1 w hw).2)
    have hsing_eq : analyticDiskZeroCount f z (δ₀ z) = (analyticOrderAt f z).toNat := by
      unfold analyticDiskZeroCount
      have hsupp : (fun u : ℂ => if u ∈ Metric.ball z (δ₀ z) then (analyticOrderAt f u).toNat else 0).support ⊆ ({z} : Finset ℂ) := by
        intro u hu
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hu
        obtain ⟨hu_b, hu_ord⟩ := hu
        by_contra hne
        have hne' : u ≠ z := fun heq => hne (Finset.mem_singleton.mpr heq)
        have hu_b' : u ∈ Metric.ball z (δ z hz) := by rwa [← hδ_eq]
        have hnz := hδ_nz z hz u (Metric.ball_subset_ball (by linarith [hδ_pos z hz]) hu_b') hne'
        have hord0 : analyticOrderAt f u = 0 := by
          by_contra hne0
          exact hnz ((analyticOrderAt_ne_zero.mp hne0).2)
        exact hu_ord (by simp [hord0])
      rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton]
      simp only [Metric.mem_ball_self (hδ₀_pos z), ↓reduceIte]
    refine ⟨hHd_ne, ?_⟩
    rw [← hpoly_eq]
    exact han_eq.2.trans hsing_eq
  have hcomp_scale : ∀ (P : ℝ[X]) {c : ℝ}, c ≠ 0 →
      nonrealRootCount (P.comp (Polynomial.C c * Polynomial.X)) = nonrealRootCount P := by
    intro P c hc
    by_cases hP0 : P = 0
    · subst hP0; simp [nonrealRootCount]
    · let PC : ℂ[X] := P.map Complex.ofRealHom
      have hPC0 : PC ≠ 0 := Polynomial.map_ne_zero hP0
      have hmap : (P.comp (Polynomial.C c * Polynomial.X)).map Complex.ofRealHom =
          PC.comp (Polynomial.C (c : ℂ) * Polynomial.X) := by
        rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]; rfl
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      have hroots : (PC.comp (Polynomial.C (c : ℂ) * Polynomial.X)).roots =
          PC.roots.map (fun r => (c : ℂ)⁻¹ * r) := by
        have hfac := (IsAlgClosed.splits PC).eq_prod_roots
        have hprod : PC.comp (Polynomial.C (c : ℂ) * Polynomial.X) =
            Polynomial.C ((c : ℂ) ^ PC.roots.card * PC.leadingCoeff) *
              (PC.roots.map (fun r => Polynomial.X - Polynomial.C ((c : ℂ)⁻¹ * r))).prod := by
          nth_rw 1 [hfac]
          rw [Polynomial.mul_comp, Polynomial.C_comp]
          have hm : (PC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod.comp
                (Polynomial.C (c : ℂ) * Polynomial.X) =
              Polynomial.C ((c : ℂ) ^ PC.roots.card) *
                (PC.roots.map (fun r => Polynomial.X - Polynomial.C ((c : ℂ)⁻¹ * r))).prod := by
            induction PC.roots using Multiset.induction_on with
            | empty => simp
            | cons a s ih =>
              rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, Polynomial.sub_comp,
                Polynomial.X_comp, Polynomial.C_comp, ih, Multiset.card_cons, pow_succ,
                Multiset.map_cons, Multiset.prod_cons, Polynomial.C_mul]
              have hlin : Polynomial.C (c : ℂ) * Polynomial.X - Polynomial.C a =
                  Polynomial.C (c : ℂ) * (Polynomial.X - Polynomial.C ((c : ℂ)⁻¹ * a)) := by
                rw [mul_sub, ← Polynomial.C_mul, mul_inv_cancel_left₀ hcC]
              rw [hlin]; ring
          rw [hm, Polynomial.C_mul]; ring
        rw [hprod, Polynomial.roots_C_mul _ (mul_ne_zero (pow_ne_zero _ hcC) (Polynomial.leadingCoeff_ne_zero.mpr hPC0))]
        clear hprod hfac
        induction PC.roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          have ha_ne : Polynomial.X - Polynomial.C ((c : ℂ)⁻¹ * a) ≠ 0 := Polynomial.X_sub_C_ne_zero _
          have hs_ne : (s.map (fun r => Polynomial.X - Polynomial.C ((c : ℂ)⁻¹ * r))).prod ≠ 0 :=
            Multiset.prod_ne_zero fun h0 => by
              obtain ⟨r, _, hr0⟩ := Multiset.mem_map.mp h0
              exact Polynomial.X_sub_C_ne_zero _ hr0
          rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul (mul_ne_zero ha_ne hs_ne),
            Polynomial.roots_X_sub_C, ih, Multiset.map_cons]
          simp
      unfold nonrealRootCount
      rw [hmap, hroots, Multiset.filter_map, Multiset.card_map]
      congr 1
      refine Multiset.filter_congr fun w _ => ?_
      have him_eq : ((c : ℂ)⁻¹ * w).im = c⁻¹ * w.im := by
        rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [Function.comp_apply, him_eq]
      simp [inv_ne_zero hc]
  obtain ⟨D₀, hD₀⟩ := ((Filter.eventually_all_finset S).mpr hrouche_z).and (Filter.eventually_ge_atTop 1) |>.exists_forall_of_atTop
  refine ⟨D₀, fun d hd => ?_⟩
  have hd_spec := hD₀ d hd
  have hlower : ν ≤ nonrealRootCount (jensenPoly γ d n) := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact Nat.zero_le _
    · let H_d := (jensenPoly γ d n).comp (Polynomial.C (d : ℝ)⁻¹ * Polynomial.X)
      have hHd_real : H_d ≠ 0 := fun h0 => (hd_spec.1 z₀ hz₀).1 (by simp [H_d, h0])
      have hd_pos : 0 < d := hd_spec.2
      rw [← hcomp_scale (jensenPoly γ d n) (inv_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne')),
        nonrealRootCount_eq_two_mul_pos hHd_real]
      refine Nat.mul_le_mul_left 2 ?_
      have hsum_le : ∑ z ∈ S, polyDiskZeroCount (H_d.map Complex.ofRealHom) z (δ₀ z) ≤
          ((H_d.map Complex.ofRealHom).roots.filter (fun w : ℂ => 0 < w.im)).card := by
        refine multiset_filter_sum_le_of_disjoint (H_d.map Complex.ofRealHom).roots S
          (fun z w => w ∈ Metric.ball z (δ₀ z)) (fun w => 0 < w.im) ?_ ?_
        · intro z₁ hz₁ z₂ hz₂ hne w ⟨hw1, hw2⟩
          rw [Metric.mem_ball, dist_eq_norm, hδ₀_eq z₁ hz₁] at hw1
          rw [Metric.mem_ball, dist_eq_norm, hδ₀_eq z₂ hz₂] at hw2
          have hsep1 := hδ_sep z₁ hz₁ z₂ hz₂ hne.symm
          have hsep2 := hδ_sep z₂ hz₂ z₁ hz₁ hne
          have hsym : ‖z₂ - z₁‖ = ‖z₁ - z₂‖ := norm_sub_rev z₂ z₁
          rw [hsym] at hsep2
          have htri : ‖z₁ - z₂‖ ≤ ‖w - z₁‖ + ‖w - z₂‖ := by
            calc ‖z₁ - z₂‖ = ‖(w - z₂) - (w - z₁)‖ := by ring_nf
              _ ≤ ‖w - z₂‖ + ‖w - z₁‖ := norm_sub_le _ _
              _ = ‖w - z₁‖ + ‖w - z₂‖ := add_comm _ _
          linarith [norm_nonneg (z₁ - z₂)]
        · intro z hz w hw
          have hdist : ‖w - z‖ < δ z hz := by
            simpa [Metric.mem_ball, dist_eq_norm, hδ₀_eq z hz] using hw
          have him_d : |w.im - z.im| < δ z hz :=
            lt_of_le_of_lt (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)) hdist
          linarith [hδ_im z hz, hS_im z hz, (abs_lt.mp him_d).1]
      refine le_trans ?_ hsum_le
      exact Finset.sum_le_sum fun z hz => (hd_spec.1 z hz).2.ge
  exact le_antisymm (hupper d) hlower

end

#print axioms nonrealRootCount_sup_eq_limit

end ExactFlickerTheorem.RiemannHypothesis.Research.NonrealSupremumLimitPrelims