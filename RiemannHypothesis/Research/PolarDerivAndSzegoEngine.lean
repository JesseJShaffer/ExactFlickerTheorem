module

public import RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers
public import RiemannHypothesis.Research.PolyaSchurMultipliersAndRow0GlobalEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PolarDerivAndSzegoEngine

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers

@[expose] public section

/-!
# `GRH35` (Lane S4 Part 1): Complex Polar Derivative & All-Degree Szegő Composition Engine

Provides the all-degree (`∀ d ≥ 0`) complex polar derivative and Szegő composition foundation:
1. `polarDeriv` & `iterPolarDeriv` half-plane invariance (`polarDeriv_preserves_noUpperRoots`);
2. Universal all-degree Szegő composition (`szegoComp d A B`) for same-sign real-rooted `A`
   (`szegoComp_hyperbolic_of_allNeg` and `szegoComp_hyperbolic_of_allPos`);
3. Shared polynomial coefficient helpers, `allNegRoots_coeff_sameSign`,
   `nonneg_ratio_hyperbolic_allNegRoots`, and `hurwitz_poly_of_coeff_tendsto`.
-/

-- ============================================================================
-- SECTION 1: DEFINITIONS, COEFFICIENT ALGEBRA & HURWITZ CONVERGENCE HELPER
-- ============================================================================

/-- Complex polar derivative `D_ζ^{(d)} f = d * f + (ζ - X) * f'`. -/
noncomputable def polarDeriv (d : ℕ) (ζ : ℂ) (f : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (d : ℂ) * f + (Polynomial.C ζ - Polynomial.X) * Polynomial.derivative f

/-- Iterated polar derivative descending degree `d, d - 1, ...` along `L : List ℂ`. -/
noncomputable def iterPolarDeriv : ℕ → List ℂ → Polynomial ℂ → Polynomial ℂ
  | _, [], f => f
  | d, ζ :: rest, f => iterPolarDeriv (d - 1) rest (polarDeriv d ζ f)

/-- Degree-`d` Szegő composition `∑_{k ≤ d} (A_k B_k / C(d, k)) X^k`. -/
noncomputable def szegoComp (d : ℕ) (A B : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (A.coeff k * B.coeff k / (Nat.choose d k : ℝ)) * Polynomial.X ^ k

theorem real_splits_of_hyperbolic {P : Polynomial ℝ} (hP : IsHyperbolicRealPoly P) : P.Splits :=
  Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) fun a ha =>
    ⟨a.re, by apply Complex.ext <;> simp [hP a (by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact Polynomial.isRoot_of_mem_roots ha)]⟩

theorem hyperbolic_ne_zero {P : Polynomial ℝ} (hP : IsHyperbolicRealPoly P) : P ≠ 0 :=
  fun h0 => by have hI := hP Complex.I (by rw [h0, map_zero]); simp only [Complex.I_im] at hI; norm_num at hI

theorem sum_range_coeff_X_pow (n : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j).coeff k =
      if k < n then c k else 0 := by
  change Polynomial.lcoeff ℝ k (∑ j ∈ Finset.range n,
    Polynomial.C (c j) * (Polynomial.X : Polynomial ℝ) ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k (fun _ _ h => by simp [Ne.symm h])
      (fun h => absurd (Finset.mem_range.mpr hkn) h)]; simp
  · exact Finset.sum_eq_zero fun b hb => by
      simp [show k ≠ b from fun heq => hkn (heq ▸ Finset.mem_range.mp hb)]

theorem szegoComp_coeff (d : ℕ) (A B : Polynomial ℝ) (k : ℕ) :
    (szegoComp d A B).coeff k =
      if k ≤ d then A.coeff k * B.coeff k / (Nat.choose d k : ℝ) else 0 := by
  unfold szegoComp; rw [sum_range_coeff_X_pow]; simp only [Nat.lt_succ_iff]

theorem tendsto_finset_prod' {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (L : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) l (𝓝 (∏ i ∈ s, L i)) := by
  induction s using Finset.cons_induction with
  | empty => simp; exact tendsto_const_nhds
  | cons a s _ ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self _ _)).mul (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

theorem hurwitz_poly_of_coeff_tendsto {D : ℕ} {P_seq : ℕ → Polynomial ℝ} {Q : Polynomial ℝ}
    (hdeg : ∀ N : ℕ, (P_seq N).natDegree ≤ D) (hQ_deg : Q.natDegree ≤ D) (hQ_ne : Q ≠ 0)
    (hcoeff : ∀ k ≤ D, Tendsto (fun N => (P_seq N).coeff k) atTop (𝓝 (Q.coeff k)))
    (hhyp : ∀ᶠ N in atTop, IsHyperbolicRealPoly (P_seq N)) :
    IsHyperbolicRealPoly Q := by
  let G : ℂ → ℂ := fun z => Polynomial.aeval z Q
  let F : ℕ → ℂ → ℂ := fun N z => Polynomial.aeval z (P_seq N)
  have hdiff : ∀ (T : Polynomial ℝ), Differentiable ℂ (fun z : ℂ => Polynomial.aeval z T) := fun T => by
    have heq : (fun z : ℂ => Polynomial.aeval z T) = fun z =>
        ∑ k ∈ Finset.range (T.natDegree + 1), (T.coeff k : ℂ) * z ^ k :=
      funext fun z => by rw [Polynomial.aeval_eq_sum_range]; simp [Complex.real_smul]
    rw [heq]; exact Differentiable.fun_sum fun _ _ => (differentiable_const _).mul (differentiable_id.pow _)
  have hG_ne0 : ∃ w : ℂ, G w ≠ 0 := by
    have hQC : Q.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hQ_ne
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (Q.map (algebraMap ℝ ℂ)).roots.toFinset
    refine ⟨w, fun h0 => hw (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQC).mpr ?_))⟩
    change (Q.map (algebraMap ℝ ℂ)).eval w = 0; rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact h0
  have h_unif : ∀ R : ℝ, 0 < R → TendstoUniformlyOn F G atTop (Metric.closedBall 0 R) := fun R _ => by
    set M : ℝ := max 1 R; have hM1 : 1 ≤ M := le_max_left 1 R; have hRM : R ≤ M := le_max_right 1 R
    let err : ℕ → ℝ := fun N => ∑ k ∈ Finset.range (D + 1), |(P_seq N).coeff k - Q.coeff k| * M ^ D
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range (D + 1), (0 : ℝ) := by simp
      dsimp only [err]; rw [h0]; refine tendsto_finset_sum' _ _ _ fun k hk => ?_
      have hs := ((hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).sub
        (tendsto_const_nhds (x := Q.coeff k))).abs.mul_const (M ^ D)
      rwa [sub_self, abs_zero, zero_mul] at hs
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (herr_lim.eventually (eventually_lt_nhds hε))
    rw [Filter.eventually_atTop]; refine ⟨N₁, fun N hN z hz => ?_⟩
    have hzM : ‖z‖ ≤ M := (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ R).trans hRM
    have hsum : ∀ (T : Polynomial ℝ), T.natDegree ≤ D →
        Polynomial.aeval z T = ∑ k ∈ Finset.range (D + 1), (T.coeff k : ℂ) * z ^ k := fun T hT => by
      rw [Polynomial.aeval_eq_sum_range]; simp only [Complex.real_smul]
      exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hT)) fun k _ hk => by
        rw [Finset.mem_range, not_lt] at hk; rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.ofReal_zero, zero_mul]
    rw [dist_eq_norm]; dsimp only [G, F]; rw [hsum Q hQ_deg, hsum (P_seq N) (hdeg N), ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)) (hN₁ N hN)
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg z) hzM k).trans
      (pow_le_pow_right₀ hM1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))) (abs_nonneg _)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hhyp
  have h_unif' : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun n => F (N₀ + n)) G atTop (Metric.closedBall 0 R) := fun R hR => by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (h_unif R hR)) ε hε)
    rw [Filter.eventually_atTop]; exact ⟨N₁, fun n hn z hz => hN₁ (N₀ + n) (le_trans hn (Nat.le_add_left n N₀)) z hz⟩
  intro z₀ hz₀
  exact hurwitz_real_zeros_of_uniform_limit_entire (fun n => hdiff (P_seq (N₀ + n))) (hdiff Q)
    hG_ne0 h_unif' (fun n _ z hz => hN₀ (N₀ + n) (Nat.le_add_right N₀ n) z hz) hz₀

theorem allNegRoots_coeff_sameSign {A : Polynomial ℝ} (hA : IsHyperbolicRealPoly A)
    (hneg : ∀ r : ℝ, A.eval r = 0 → r ≤ 0) :
    (∀ k : ℕ, 0 ≤ A.coeff k / A.leadingCoeff) ∧
    (A.coeff 0 ≠ 0 → ∀ k ≤ A.natDegree, 0 < A.coeff k / A.leadingCoeff) := by
  have hA0 := hyperbolic_ne_zero hA
  have hspl := real_splits_of_hyperbolic hA
  have hcard : A.roots.card = A.natDegree := hspl.natDegree_eq_card_roots.symm
  have hr_neg : ∀ r ∈ A.roots, r ≤ 0 := fun r hr => hneg r ((Polynomial.mem_roots hA0).mp hr)
  have hms_nn : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) →
      ∀ k : ℕ, 0 ≤ ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff k := fun s hs k => by
    induction s using Multiset.induction_on generalizing k with
    | empty => simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
    | @cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have ha : 0 ≤ -a := neg_nonneg.mpr (hs a (Multiset.mem_cons_self a t))
      have ht : ∀ r ∈ t, r ≤ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      have h1 : 0 ≤ (if 1 ≤ k then ((t.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff (k - 1) else 0) := by
        split_ifs; exact ih ht (k - 1); exact le_rfl
      have hX : (Polynomial.X * (t.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff k =
          if 1 ≤ k then ((t.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff (k - 1) else 0 := by
        cases k with | zero => simp | succ _ => simp [Polynomial.coeff_X_mul]
      rw [hX]; nlinarith [ih ht k]
  have hlc : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
  refine ⟨fun k => ?_, fun hc0 k hkd => ?_⟩
  · nth_rw 1 [hspl.eq_prod_roots]
    rw [Polynomial.coeff_C_mul, mul_div_cancel_left₀ _ hlc]; exact hms_nn A.roots hr_neg k
  · have hr_lt : ∀ r ∈ A.roots, r < 0 := fun r hr =>
      lt_of_le_of_ne (hr_neg r hr) fun h0 => hc0 (by
        have hr0 : A.eval r = 0 := (Polynomial.mem_roots hA0).mp hr
        rw [h0] at hr0; rw [Polynomial.coeff_zero_eq_eval_zero]; exact hr0)
    have hms_pos : ∀ s : Multiset ℝ, (∀ r ∈ s, r < 0) →
        ∀ k ≤ s.card, 0 < ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff k := fun s hs k hk => by
      induction s using Multiset.induction_on generalizing k with
      | empty => simp only [Multiset.card_zero, Nat.le_zero] at hk; subst hk; simp
      | @cons a t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have ha : 0 < -a := neg_pos.mpr (hs a (Multiset.mem_cons_self a t))
        have ht : ∀ r ∈ t, r < 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
        have ht_nn := hms_nn t (fun r hr => (ht r hr).le)
        rw [Multiset.card_cons] at hk
        cases k with
        | zero =>
          simp only [Polynomial.coeff_X_mul_zero, zero_sub]
          nlinarith [ih ht 0 (Nat.zero_le t.card)]
        | succ m =>
          rw [Polynomial.coeff_X_mul]
          have h1 := ih ht m (Nat.le_of_lt_succ hk); have h2 := ht_nn (m + 1); nlinarith
    nth_rw 1 [hspl.eq_prod_roots]
    rw [Polynomial.coeff_C_mul, mul_div_cancel_left₀ _ hlc]; exact hms_pos A.roots hr_lt k (hcard ▸ hkd)

theorem nonneg_ratio_hyperbolic_allNegRoots {Q : Polynomial ℝ} (hQ : IsHyperbolicRealPoly Q)
    (hnn : ∀ k : ℕ, 0 ≤ Q.coeff k / Q.leadingCoeff) :
    ∀ r : ℝ, Q.eval r = 0 → r ≤ 0 := fun r hr => by
  by_contra hlt; have hr_pos : 0 < r := not_le.mp hlt
  have hQ0 := hyperbolic_ne_zero hQ
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hev0 : (Polynomial.C Q.leadingCoeff⁻¹ * Q).eval r = 0 := by simp [hr]
  rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_C_mul (inv_ne_zero hlc)] at hev0
  have hterm_nn : ∀ k ∈ Finset.range (Q.natDegree + 1),
      0 ≤ (Polynomial.C Q.leadingCoeff⁻¹ * Q).coeff k * r ^ k := fun k _ => by
    rw [Polynomial.coeff_C_mul, inv_mul_eq_div]; exact mul_nonneg (hnn k) (pow_nonneg hr_pos.le k)
  have hd_mem : Q.natDegree ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hd_pos : 0 < (Polynomial.C Q.leadingCoeff⁻¹ * Q).coeff Q.natDegree * r ^ Q.natDegree := by
    rw [Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, inv_mul_cancel₀ hlc, one_mul]
    exact pow_pos hr_pos _
  linarith [Finset.single_le_sum hterm_nn hd_mem]

-- ============================================================================
-- SECTION 2: COMPLEX POLAR DERIVATIVE HALF-PLANE INVARIANCE
-- ============================================================================

private theorem multiset_norm_sum_sq_le (s : Multiset ℝ) :
    s.sum ^ 2 ≤ (s.card : ℝ) * (s.map (fun x => x ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons, Nat.cast_add, Nat.cast_one]
    rcases Nat.eq_zero_or_pos t.card with ht0 | ht_pos
    · obtain rfl := Multiset.card_eq_zero.mp ht0; simp
    · have hid : (t.card : ℝ) * (((t.card : ℝ) + 1) * (a ^ 2 + (t.map (fun x => x ^ 2)).sum) -
          (a + t.sum) ^ 2) =
          ((t.card : ℝ) * a - t.sum) ^ 2 +
            ((t.card : ℝ) + 1) * ((t.card : ℝ) * (t.map (fun x => x ^ 2)).sum - t.sum ^ 2) := by ring
      have hnn : 0 ≤ (t.card : ℝ) * (((t.card : ℝ) + 1) * (a ^ 2 + (t.map (fun x => x ^ 2)).sum) -
          (a + t.sum) ^ 2) := by
        rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr ih))
      have htR : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr ht_pos
      nlinarith

private theorem deriv_div_eq_sum_inv_multiset (c : ℂ) (s : Multiset ℂ) (w : ℂ)
    (hc : c ≠ 0) (hw : ∀ α ∈ s, w ≠ α) :
    (Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).eval w ≠ 0 ∧
    (Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).derivative.eval w /
      (Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).eval w =
      (s.map (fun α => (w - α)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [hc]
  | @cons a t ih =>
    have hwa : w - a ≠ 0 := sub_ne_zero.mpr (hw a (Multiset.mem_cons_self a t))
    have ih' := ih fun α hα => hw α (Multiset.mem_cons_of_mem hα)
    set Q := Polynomial.C c * (t.map (fun α => Polynomial.X - Polynomial.C α)).prod
    have hP_eq : Polynomial.C c * ((a ::ₘ t).map (fun α => Polynomial.X - Polynomial.C α)).prod =
        (Polynomial.X - Polynomial.C a) * Q := by simp only [Multiset.map_cons, Multiset.prod_cons, Q]; ring
    rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine ⟨mul_ne_zero hwa ih'.1, ?_⟩
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, Polynomial.eval_add]
    conv_lhs => arg 1; arg 2; rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih'.2]
    field_simp [hwa, ih'.1]

private theorem multiset_map_sum_le {α : Type*} (s : Multiset α) (g h : α → ℝ)
    (hgh : ∀ x ∈ s, g x ≤ h x) : (s.map g).sum ≤ (s.map h).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (hgh a (Multiset.mem_cons_self a t)) (ih fun x hx => hgh x (Multiset.mem_cons_of_mem hx))

/-- **Complex Polar Derivative Half-Plane Invariance:** -/
theorem polarDeriv_preserves_noUpperRoots {d : ℕ} (hd : 1 ≤ d) {ζ : ℂ} (hζ : 0 < ζ.im)
    {f : Polynomial ℂ} (hf0 : f ≠ 0) (hf_deg : f.natDegree ≤ d)
    (hf_no : ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) :
    polarDeriv d ζ f ≠ 0 ∧ (polarDeriv d ζ f).natDegree ≤ d - 1 ∧
    (∀ w : ℂ, 0 < w.im → (polarDeriv d ζ f).eval w ≠ 0) := by
  have hno : ∀ w : ℂ, 0 < w.im → (polarDeriv d ζ f).eval w ≠ 0 := fun w hw hpd => by
    have hfw : f.eval w ≠ 0 := hf_no w hw
    rcases Nat.eq_zero_or_pos f.natDegree with hdeg0 | _
    · have hfc := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hev : (polarDeriv d ζ f).eval w = (d : ℂ) * f.eval w := by
        nth_rw 1 [hfc]; nth_rw 2 [hfc]; unfold polarDeriv; rw [Polynomial.derivative_C]; simp
      rw [hev] at hpd
      exact (mul_eq_zero.mp hpd).elim (fun h0 => (Nat.cast_pos.mpr hd).ne'
        (Complex.ofReal_injective (by simpa using h0))) hfw
    · have hspl := IsAlgClosed.splits f; have hfac := hspl.eq_prod_roots
      have hcard : f.roots.card = f.natDegree := hspl.natDegree_eq_card_roots.symm
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hf0
      have hw_roots : ∀ α ∈ f.roots, w ≠ α := fun α hα heq => hfw (heq ▸ (Polynomial.mem_roots hf0).mp hα)
      have hα_im : ∀ α ∈ f.roots, α.im ≤ 0 := fun α hα => by
        by_contra hlt; exact hf_no α (not_le.mp hlt) ((Polynomial.mem_roots hf0).mp hα)
      have hlog := (deriv_div_eq_sum_inv_multiset f.leadingCoeff f.roots w hlc hw_roots).2
      rw [← hfac] at hlog; set S : ℂ := f.derivative.eval w / f.eval w
      have hpd_eq : (d : ℂ) + (ζ - w) * S = 0 := by
        unfold polarDeriv at hpd
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X] at hpd
        have : ((d : ℂ) + (ζ - w) * S) * f.eval w = 0 := by dsimp only [S]; field_simp [hfw]; linear_combination hpd
        exact (mul_eq_zero.mp this).resolve_right hfw
      have hS_ne : S ≠ 0 := fun h0 => by
        rw [h0, mul_zero, add_zero] at hpd_eq
        exact absurd (by simpa using congrArg Complex.re hpd_eq : d = 0) (Nat.one_le_iff_ne_zero.mp hd)
      have hnorm_sum_sq : (f.roots.map (fun α => ‖(w - α)⁻¹‖)).sum ^ 2 ≤
          (f.roots.card : ℝ) * (f.roots.map (fun α => ‖(w - α)⁻¹‖ ^ 2)).sum := by
        simpa only [Multiset.card_map, Multiset.map_map, Function.comp_def] using
          multiset_norm_sum_sq_le (f.roots.map (fun α => ‖(w - α)⁻¹‖))
      have hS_sq_le : Complex.normSq S ≤
          (f.roots.card : ℝ) * (f.roots.map (fun α => Complex.normSq ((w - α)⁻¹))).sum := by
        rw [Complex.normSq_eq_norm_sq]
        have htri : ‖S‖ ≤ (f.roots.map (fun α => ‖(w - α)⁻¹‖)).sum := by
          simpa only [hlog, Multiset.map_map, Function.comp_def] using
            norm_multiset_sum_le (f.roots.map (fun α => (w - α)⁻¹))
        refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hnorm_sum_sq.trans_eq ?_)
        congr 1; exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ => (Complex.normSq_eq_norm_sq _).symm)
      have hsum_neg_im : (f.roots.map (fun α => -((w - α)⁻¹).im)).sum = -S.im := by
        rw [hlog]; clear hlog hpd_eq hS_ne hnorm_sum_sq hS_sq_le
        induction f.roots using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Complex.add_im]; ring
      have hw_sum_le : w.im * (f.roots.map (fun α => Complex.normSq ((w - α)⁻¹))).sum ≤ -S.im := by
        rw [← hsum_neg_im]
        have hmul_sum : w.im * (f.roots.map (fun α => Complex.normSq ((w - α)⁻¹))).sum =
            (f.roots.map (fun α => w.im * Complex.normSq ((w - α)⁻¹))).sum := by
          clear hsum_neg_im hS_sq_le hnorm_sum_sq hlog
          induction f.roots using Multiset.induction_on with
          | empty => simp
          | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih]
        rw [hmul_sum]; refine multiset_map_sum_le f.roots _ _ fun α hα => ?_
        simp only [Complex.normSq_inv, Complex.inv_im, Complex.sub_im]
        rw [← div_eq_mul_inv, neg_div, neg_neg,
          div_le_div_iff_of_pos_right (Complex.normSq_pos.mpr (sub_ne_zero.mpr (hw_roots α hα)))]
        linarith [hα_im α hα]
      have hns_S : 0 < Complex.normSq S := Complex.normSq_pos.mpr hS_ne
      have hmain_le : w.im * Complex.normSq S ≤ (d : ℝ) * (-S.im) := by
        have h1 : w.im * Complex.normSq S ≤ (f.roots.card : ℝ) * (-S.im) := by nlinarith
        have hS_im_nn : 0 ≤ -S.im := by nlinarith
        have hfd : (f.roots.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard ▸ hf_deg
        exact h1.trans (mul_le_mul_of_nonneg_right hfd hS_im_nn)
      have hw_ζ : w - ζ = ((d : ℂ) * starRingEnd ℂ S) / (Complex.normSq S : ℂ) := by
        have hS_conj : S * starRingEnd ℂ S = (Complex.normSq S : ℂ) := by
          rw [mul_comm, Complex.conj_mul']; norm_cast; exact (Complex.normSq_eq_norm_sq S).symm
        have h1 : (w - ζ) * S = (d : ℂ) := by linear_combination -hpd_eq
        have hnsC : (Complex.normSq S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hns_S.ne'
        rw [eq_div_iff hnsC, ← hS_conj]; linear_combination starRingEnd ℂ S * h1
      have him_eq : w.im - ζ.im = (d : ℝ) * (-S.im) / Complex.normSq S := by
        have h := congrArg Complex.im hw_ζ
        rw [Complex.sub_im, Complex.div_ofReal_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero, Complex.conj_im] at h; linarith
      have him_le : w.im ≤ w.im - ζ.im := by rw [him_eq, le_div_iff₀ hns_S]; exact hmain_le
      linarith
  have hne : polarDeriv d ζ f ≠ 0 := fun h0 => hno Complex.I (by simp) (by rw [h0, Polynomial.eval_zero])
  have hdeg : (polarDeriv d ζ f).natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    have hmd : d ≤ m := by linarith [Nat.sub_add_cancel hd]
    unfold polarDeriv; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by linarith : f.natDegree < m + 1)]
    simp only [mul_zero, zero_mul, zero_sub]
    rcases eq_or_lt_of_le hmd with rfl | hgt
    · cases d with
      | zero => exact absurd hd (Nat.not_succ_le_zero 0)
      | succ n => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by linarith : f.natDegree < m), mul_zero, zero_add]
      cases m with
      | zero => exact absurd hgt (Nat.not_lt_zero _)
      | succ k => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by linarith : f.natDegree < k + 1), zero_mul, neg_zero]
  exact ⟨hne, hdeg, hno⟩

private theorem iterPolarDeriv_linear (d : ℕ) (L : List ℂ) :
    (∀ c f, iterPolarDeriv d L (Polynomial.C c * f) = Polynomial.C c * iterPolarDeriv d L f) ∧
    (∀ f g, iterPolarDeriv d L (f + g) = iterPolarDeriv d L f + iterPolarDeriv d L g) := by
  induction L generalizing d with
  | nil => simp [iterPolarDeriv]
  | cons ζ rest ih =>
    constructor
    · intro c f; simp only [iterPolarDeriv, polarDeriv]
      rw [Polynomial.derivative_C_mul]
      have heq : Polynomial.C (d : ℂ) * (Polynomial.C c * f) +
          (Polynomial.C ζ - Polynomial.X) * (Polynomial.C c * f.derivative) =
          Polynomial.C c * (Polynomial.C (d : ℂ) * f + (Polynomial.C ζ - Polynomial.X) * f.derivative) := by ring
      rw [heq, (ih (d - 1)).1]
    · intro f g; simp only [iterPolarDeriv, polarDeriv]
      rw [Polynomial.derivative_add]
      have heq : Polynomial.C (d : ℂ) * (f + g) + (Polynomial.C ζ - Polynomial.X) * (f.derivative + g.derivative) =
          (Polynomial.C (d : ℂ) * f + (Polynomial.C ζ - Polynomial.X) * f.derivative) +
          (Polynomial.C (d : ℂ) * g + (Polynomial.C ζ - Polynomial.X) * g.derivative) := by ring
      rw [heq, (ih (d - 1)).2]

private theorem iterPolarDeriv_one_add_X_pow (m : ℕ) (L : List ℂ) (hL : L.length = m) (t : ℂ) :
    (iterPolarDeriv m L ((1 + Polynomial.C t * Polynomial.X) ^ m)).eval 0 =
      (Nat.factorial m : ℂ) * (L.map (fun ζ => 1 + ζ * t)).prod := by
  induction L generalizing m with
  | nil => simp only [List.length_nil] at hL; subst hL; simp [iterPolarDeriv]
  | cons ζ rest ih =>
    simp only [List.length_cons] at hL; subst hL; simp only [iterPolarDeriv, Nat.add_sub_cancel]
    have hpd : polarDeriv (rest.length + 1) ζ ((1 + Polynomial.C t * Polynomial.X) ^ (rest.length + 1)) =
        Polynomial.C ((rest.length + 1 : ℂ) * (1 + ζ * t)) * (1 + Polynomial.C t * Polynomial.X) ^ rest.length := by
      unfold polarDeriv; rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
        zero_add, Polynomial.derivative_C_mul_X]
      have heq : (1 + Polynomial.C t * Polynomial.X) ^ (rest.length + 1) =
          (1 + Polynomial.C t * Polynomial.X) ^ rest.length * (1 + Polynomial.C t * Polynomial.X) := by ring
      rw [heq]; push_cast; simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1]; ring
    rw [hpd, (iterPolarDeriv_linear rest.length rest).1, Polynomial.eval_mul, Polynomial.eval_C,
      ih rest.length rfl, Nat.factorial_succ, List.map_cons, List.prod_cons]
    push_cast; ring

-- ============================================================================
-- SECTION 3: UNIVERSAL ALL-DEGREE SZEGŐ COMPOSITION THEOREM
-- ============================================================================

private theorem szegoComp_hyperbolic_posProd {d : ℕ} (_hd : 1 ≤ d) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    {S : Multiset ℝ} (hS_card : S.card = d) (hS_pos : ∀ s ∈ S, 0 < s)
    {B : Polynomial ℝ} (hB_hyp : IsHyperbolicRealPoly B) (hB_deg : B.natDegree ≤ d) :
    IsHyperbolicRealPoly (szegoComp d (Polynomial.C c₀ * (S.map (fun s => 1 + Polynomial.C s⁻¹ * Polynomial.X)).prod) B) := by
  set P := Polynomial.C c₀ * (S.map (fun s => 1 + Polynomial.C s⁻¹ * Polynomial.X)).prod
  have hno_upper : ∀ z₀ : ℂ, 0 < z₀.im → Polynomial.aeval z₀ (szegoComp d P B) ≠ 0 := fun z₀ hz₀ hzero => by
    let L : List ℂ := S.toList.map (fun s => z₀ * ((s⁻¹ : ℝ) : ℂ))
    have hL_len : L.length = d := by dsimp only [L]; rw [List.length_map, Multiset.length_toList, hS_card]
    have hL_im : ∀ ζ ∈ L, 0 < ζ.im := fun ζ hζ => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hζ
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith [mul_pos hz₀ (inv_pos.mpr (hS_pos s (Multiset.mem_toList.mp hs)))]
    have hinv : ∀ (m : ℕ) (K : List ℂ) (f : Polynomial ℂ), K.length ≤ m → (∀ ζ ∈ K, 0 < ζ.im) →
        f ≠ 0 → f.natDegree ≤ m → (∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) →
        iterPolarDeriv m K f ≠ 0 ∧ (iterPolarDeriv m K f).natDegree ≤ m - K.length := by
      intro m K; induction K generalizing m with
      | nil => intro f _ _ hf0 hfdeg _; exact ⟨hf0, by simpa [iterPolarDeriv] using hfdeg⟩
      | cons ζ rest ihK =>
        intro f hKm hKim hf0 hfdeg hfno
        have hm1 : 1 ≤ m := by simp only [List.length_cons] at hKm; linarith
        have hpd := polarDeriv_preserves_noUpperRoots hm1 (hKim ζ (List.mem_cons_self ..)) hf0 hfdeg hfno
        have hKm' : rest.length ≤ m - 1 := by
          simp only [List.length_cons] at hKm; have := Nat.sub_add_cancel hm1; linarith
        have hrec := ihK (m - 1) (polarDeriv m ζ f) hKm'
          (fun x hx => hKim x (List.mem_cons_of_mem ζ hx)) hpd.1 hpd.2.1 hpd.2.2
        simpa only [iterPolarDeriv, List.length_cons, Nat.sub_sub, add_comm 1 rest.length] using hrec
    let BC : Polynomial ℂ := B.map Complex.ofRealHom
    have hBC0 : BC ≠ 0 := Polynomial.map_ne_zero (hyperbolic_ne_zero hB_hyp)
    have hBC_deg : BC.natDegree ≤ d := (Polynomial.natDegree_map_le).trans hB_deg
    have hBC_no : ∀ w : ℂ, 0 < w.im → BC.eval w ≠ 0 := fun w hw hev => by
      have hev' : Polynomial.aeval w B = 0 := by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      linarith [hB_hyp w hev']
    have hG := hinv d L BC hL_len.le hL_im hBC0 hBC_deg hBC_no; rw [hL_len, Nat.sub_self] at hG
    have hG0 : (iterPolarDeriv d L BC).eval 0 ≠ 0 := fun he0 => hG.1 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hG.2)] at he0 ⊢; simp at he0; simp [he0])
    let F₁ : Polynomial ℂ := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C ((Nat.choose d k : ℂ) * (iterPolarDeriv d L (Polynomial.X ^ k)).eval 0) * Polynomial.X ^ k
    let F₂ : Polynomial ℂ := Polynomial.C (Nat.factorial d : ℂ) * (L.map (fun ζ => 1 + Polynomial.C ζ * Polynomial.X)).prod
    have hsum_lin : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℂ),
        iterPolarDeriv d L (∑ k ∈ s, g k) = ∑ k ∈ s, iterPolarDeriv d L (g k) := fun s g => by
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        conv_lhs => rw [← zero_mul (1 : Polynomial ℂ), ← Polynomial.C_0]
        rw [(iterPolarDeriv_linear d L).1, Polynomial.C_0, zero_mul]
      | cons _ _ _ ih => simp_rw [Finset.sum_cons]; rw [(iterPolarDeriv_linear d L).2, ih]
    have hF_eq : F₁ = F₂ := Polynomial.funext fun t => by
      have hbin : (1 + Polynomial.C t * Polynomial.X) ^ d =
          ∑ k ∈ Finset.range (d + 1), Polynomial.C ((Nat.choose d k : ℂ) * t ^ k) * Polynomial.X ^ k := by
        rw [add_comm 1 _, add_pow]; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring
      have hev1 : F₁.eval t = (iterPolarDeriv d L ((1 + Polynomial.C t * Polynomial.X) ^ d)).eval 0 := by
        rw [hbin, hsum_lin]; dsimp only [F₁]; simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
        refine Finset.sum_congr rfl fun k _ => ?_; rw [(iterPolarDeriv_linear d L).1]; simp; ring
      have hev_list : ∀ (K : List ℂ), (K.map (fun ζ => 1 + Polynomial.C ζ * Polynomial.X)).prod.eval t =
          (K.map (fun ζ => 1 + ζ * t)).prod := fun K => by
        induction K with | nil => simp | cons ζ rest ihK => simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, ihK]; simp
      have hev2 : F₂.eval t = (Nat.factorial d : ℂ) * (L.map (fun ζ => 1 + ζ * t)).prod := by
        dsimp only [F₂]; rw [Polynomial.eval_mul, Polynomial.eval_C, hev_list L]
      rw [hev1, hev2, iterPolarDeriv_one_add_X_pow d L hL_len t]
    have hP_comp : (P.map Complex.ofRealHom).comp (Polynomial.C z₀ * Polynomial.X) =
        Polynomial.C (c₀ : ℂ) * (L.map (fun ζ => 1 + Polynomial.C ζ * Polynomial.X)).prod := by
      dsimp only [P, L]; rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mul_comp, Polynomial.C_comp]
      have hS_prod : ((S.map (fun s => 1 + Polynomial.C s⁻¹ * Polynomial.X)).prod.map Complex.ofRealHom).comp
          (Polynomial.C z₀ * Polynomial.X) =
          (S.toList.map (fun s => 1 + Polynomial.C (z₀ * ((s⁻¹ : ℝ) : ℂ)) * Polynomial.X)).prod := by
        conv_lhs => rw [← Multiset.coe_toList S, Multiset.map_coe, Multiset.prod_coe]
        rw [Polynomial.map_list_prod, List.map_map, Polynomial.list_prod_comp, List.map_map]
        congr 1; refine List.map_congr_left fun s _ => ?_
        simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]; ring
      rw [hS_prod, List.map_map]; rfl
    have hcoeff_id : ∀ k ≤ d, (Nat.choose d k : ℂ) * (iterPolarDeriv d L (Polynomial.X ^ k)).eval 0 =
        (Nat.factorial d : ℂ) / (c₀ : ℂ) * (P.coeff k : ℂ) * z₀ ^ k := fun k hkd => by
      have h1 : F₁.coeff k = (Nat.choose d k : ℂ) * (iterPolarDeriv d L (Polynomial.X ^ k)).eval 0 := by
        dsimp only [F₁]; change Polynomial.lcoeff ℂ k _ = _; rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single k (fun _ _ h => by simp [Ne.symm h])
          (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)) h)]; simp
      have h2 : (Polynomial.C (c₀ : ℂ) * F₂).coeff k = (Nat.factorial d : ℂ) * (P.coeff k : ℂ) * z₀ ^ k := by
        have hF2_eq : Polynomial.C (c₀ : ℂ) * F₂ = Polynomial.C (Nat.factorial d : ℂ) *
            ((P.map Complex.ofRealHom).comp (Polynomial.C z₀ * Polynomial.X)) := by
          dsimp only [F₂]; rw [hP_comp]; ring
        rw [hF2_eq, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map]
        change (Nat.factorial d : ℂ) * ((P.coeff k : ℂ) * z₀ ^ k) = _ ; ring
      rw [← h1, hF_eq]; have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
      rw [Polynomial.coeff_C_mul] at h2; apply mul_left_cancel₀ hc₀C
      calc (c₀ : ℂ) * F₂.coeff k = (Nat.factorial d : ℂ) * (P.coeff k : ℂ) * z₀ ^ k := h2
        _ = _ := by field_simp [hc₀C]
    have hG_eval_eq : (iterPolarDeriv d L BC).eval 0 =
        ((Nat.factorial d : ℂ) / (c₀ : ℂ)) * Polynomial.aeval z₀ (szegoComp d P B) := by
      have hBC_sum : BC = ∑ k ∈ Finset.range (d + 1), Polynomial.C (B.coeff k : ℂ) * Polynomial.X ^ k := by
        dsimp only [BC]; nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow (p := B)]; rw [Polynomial.map_sum]
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hB_deg)) fun k _ hk => by
          rw [Finset.mem_range, not_lt] at hk
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
          change Polynomial.C (0 : ℂ) * Polynomial.X ^ k = 0; simp
      rw [hBC_sum, hsum_lin]; simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
      unfold szegoComp; rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      have hkd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [(iterPolarDeriv_linear d L).1, Polynomial.eval_mul, Polynomial.eval_C]
      have hch_ne : (Nat.choose d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
      have hhid := hcoeff_id k hkd
      have hid2 : (iterPolarDeriv d L (Polynomial.X ^ k)).eval 0 =
          ((Nat.factorial d : ℂ) / (c₀ : ℂ) * (P.coeff k : ℂ) * z₀ ^ k) / (Nat.choose d k : ℂ) := by
        rw [eq_div_iff hch_ne, mul_comm _ (Nat.choose d k : ℂ)]; exact hhid
      rw [hid2]; simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Complex.real_smul,
        Algebra.algebraMap_eq_smul_one, mul_one, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul]; ring
    rw [hG_eval_eq, hzero, mul_zero] at hG0; exact hG0 rfl
  intro z hz; rcases lt_trichotomy z.im 0 with _ | him0 | hpos
  · have hconj : Polynomial.aeval (starRingEnd ℂ z) (szegoComp d P B) = 0 := by
      change Polynomial.aeval (Complex.conjAe z) (szegoComp d P B) = 0
      rw [Polynomial.aeval_algHom_apply Complex.conjAe z, hz, map_zero]
    exact absurd hconj (hno_upper (starRingEnd ℂ z) (by simp; linarith))
  · exact him0
  · exact absurd hz (hno_upper z hpos)

/-- **Universal All-Degree Szegő Composition Theorem (`allNeg`):** -/
theorem szegoComp_hyperbolic_of_allNeg {d : ℕ} {A B : Polynomial ℝ}
    (hA_hyp : IsHyperbolicRealPoly A) (hB_hyp : IsHyperbolicRealPoly B)
    (hA_deg : A.natDegree ≤ d) (hB_deg : B.natDegree ≤ d)
    (hA_neg : ∀ r : ℝ, A.eval r = 0 → r ≤ 0) (hne : szegoComp d A B ≠ 0) :
    IsHyperbolicRealPoly (szegoComp d A B) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have hsz : szegoComp 0 A B = Polynomial.C (A.coeff 0 * B.coeff 0) := by unfold szegoComp; simp
    intro z hz; rw [hsz, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
    exact absurd (by rw [hsz, Complex.ofReal_eq_zero.mp hz, Polynomial.C_0]) hne
  · set m := A.natDegree; set c := A.leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hyperbolic_ne_zero hA_hyp)
    have hA_spl := real_splits_of_hyperbolic hA_hyp
    have hA_card : A.roots.card = m := hA_spl.natDegree_eq_card_roots.symm
    have hA_roots_neg : ∀ r ∈ A.roots, r ≤ 0 := fun r hr =>
      hA_neg r ((Polynomial.mem_roots (hyperbolic_ne_zero hA_hyp)).mp hr)
    let ε : ℕ → ℝ := fun N => 1 / ((N + 1 : ℕ) : ℝ)
    let A_seq : ℕ → Polynomial ℝ := fun N =>
      Polynomial.C c * (A.roots.map (fun r => Polynomial.X - Polynomial.C (r - ε N))).prod *
        (1 + Polynomial.C (ε N) * Polynomial.X) ^ (d - m)
    have hAN_hyp : ∀ N : ℕ, IsHyperbolicRealPoly (szegoComp d (A_seq N) B) := fun N => by
      have hε_pos : 0 < ε N := by positivity
      let S : Multiset ℝ := A.roots.map (fun r => ε N - r) + Multiset.replicate (d - m) (ε N)⁻¹
      have hS_card : S.card = d := by simp [S, hA_card]; exact Nat.add_sub_of_le hA_deg
      have hS_pos : ∀ s ∈ S, 0 < s := fun s hs => by
        rcases Multiset.mem_add.mp hs with h1 | h2
        · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp h1; linarith [hA_roots_neg r hr]
        · rw [Multiset.eq_of_mem_replicate h2]; exact inv_pos.mpr hε_pos
      let c₀ : ℝ := c * (A.roots.map (fun r => ε N - r)).prod
      have hc₀ : c₀ ≠ 0 := mul_ne_zero hc (Multiset.prod_ne_zero fun h0 => by
        obtain ⟨r, hr, he⟩ := Multiset.mem_map.mp h0; linarith [hA_roots_neg r hr])
      have hfac1_gen : ∀ (R : Multiset ℝ), (∀ r ∈ R, r ≤ 0) →
          (R.map (fun r => Polynomial.X - Polynomial.C (r - ε N))).prod =
          Polynomial.C (R.map (fun r => ε N - r)).prod *
            (R.map (fun r => 1 + Polynomial.C (ε N - r)⁻¹ * Polynomial.X)).prod := fun R hR => by
        induction R using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          have ha_ne : ε N - a ≠ 0 := by linarith [hR a (Multiset.mem_cons_self a t)]
          have ha_eq : Polynomial.X - Polynomial.C (a - ε N) =
              Polynomial.C (ε N - a) * (1 + Polynomial.C (ε N - a)⁻¹ * Polynomial.X) := by
            rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha_ne, Polynomial.C_1,
              one_mul]; simp only [Polynomial.C_sub]; abel
          rw [ha_eq, ih fun r hr => hR r (Multiset.mem_cons_of_mem hr), Polynomial.C_mul]; ring
      have hAN_eq : A_seq N = Polynomial.C c₀ * (S.map (fun s => 1 + Polynomial.C s⁻¹ * Polynomial.X)).prod := by
        dsimp only [A_seq, c₀, S]
        rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_replicate,
          Multiset.prod_replicate, inv_inv, hfac1_gen A.roots hA_roots_neg, Polynomial.C_mul]
        simp only [Function.comp_def]; ring
      rw [hAN_eq]; exact szegoComp_hyperbolic_posProd hd1 hc₀ hS_card hS_pos hB_hyp hB_deg
    have hcoeff_lim : ∀ k ≤ d, Tendsto (fun N => (szegoComp d (A_seq N) B).coeff k) atTop
        (𝓝 ((szegoComp d A B).coeff k)) := fun k hk => by
      simp only [szegoComp_coeff, hk, ↓reduceIte]
      have hε_lim : Tendsto ε atTop (𝓝 0) := by
        dsimp only [ε]; simpa only [Nat.cast_add, Nat.cast_one] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hms_lim : ∀ (s : Multiset ℝ) (j : ℕ), Tendsto (fun N =>
          ((s.map (fun r => Polynomial.X - Polynomial.C (r - ε N))).prod).coeff j) atTop
          (𝓝 (((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff j)) := fun s => by
        induction s using Multiset.induction_on with
        | empty => intro j; simp
        | cons a t ih =>
          intro j
          have heq : ∀ N, ((a ::ₘ t).map (fun r => Polynomial.X - Polynomial.C (r - ε N))).prod.coeff j =
              (if 1 ≤ j then (t.map (fun r => Polynomial.X - Polynomial.C (r - ε N))).prod.coeff (j - 1) else 0) -
              (a - ε N) * (t.map (fun r => Polynomial.X - Polynomial.C (r - ε N))).prod.coeff j := fun N => by
            rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            cases j with | zero => simp | succ _ => simp [Polynomial.coeff_X_mul]
          have heq0 : ((a ::ₘ t).map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff j =
              (if 1 ≤ j then (t.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff (j - 1) else 0) -
              a * (t.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff j := by
            rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            cases j with | zero => simp | succ _ => simp [Polynomial.coeff_X_mul]
          simp_rw [heq, heq0]
          refine Tendsto.sub ?_ (by simpa only [sub_zero] using (((tendsto_const_nhds (x := a)).sub hε_lim).mul (ih j)))
          split_ifs; exact ih (j - 1); exact tendsto_const_nhds
      have hpow_lim : ∀ j : ℕ, Tendsto (fun N => ((1 + Polynomial.C (ε N) * Polynomial.X) ^ (d - m)).coeff j)
          atTop (𝓝 ((1 : Polynomial ℝ).coeff j)) := fun j => by
        have hce : ∀ N, ((1 + Polynomial.C (ε N) * Polynomial.X) ^ (d - m)).coeff j =
            ((Polynomial.X + 1) ^ (d - m)).coeff j * (ε N) ^ j := fun N => by
          have hc_eq : (1 + Polynomial.C (ε N) * Polynomial.X) ^ (d - m) =
              ((Polynomial.X + 1) ^ (d - m)).comp (Polynomial.C (ε N) * Polynomial.X) := by
            rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, add_comm]
          rw [hc_eq, Polynomial.comp_C_mul_X_coeff]
        simp_rw [hce]; cases j with
        | zero =>
          simp only [pow_zero, mul_one, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add, one_pow]
          exact tendsto_const_nhds
        | succ q =>
          simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
          simpa [zero_pow (Nat.succ_ne_zero q)] using
            ((hε_lim.pow (q + 1)).const_mul (((Polynomial.X + 1) ^ (d - m)).coeff (q + 1)))
      have hA_lim : Tendsto (fun N => (A_seq N).coeff k) atTop (𝓝 (A.coeff k)) := by
        have hA_eq : A.coeff k = (Polynomial.C c * (A.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod *
            (1 : Polynomial ℝ)).coeff k := by rw [mul_one, ← hA_spl.eq_prod_roots]
        rw [hA_eq]
        have hmul_lim : Tendsto (fun N => ∑ x ∈ Finset.antidiagonal k,
            c * ((A.roots.map (fun r => Polynomial.X - Polynomial.C (r - ε N))).prod).coeff x.1 *
              ((1 + Polynomial.C (ε N) * Polynomial.X) ^ (d - m)).coeff x.2) atTop
            (𝓝 (∑ x ∈ Finset.antidiagonal k,
              c * ((A.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff x.1 *
                (1 : Polynomial ℝ).coeff x.2)) :=
          tendsto_finset_sum' _ _ _ fun x _ => ((hms_lim A.roots x.1).const_mul c).mul (hpow_lim x.2)
        have hsum_rhs : (∑ x ∈ Finset.antidiagonal k,
            c * ((A.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff x.1 *
              (1 : Polynomial ℝ).coeff x.2) =
            (Polynomial.C c * (A.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod *
              (1 : Polynomial ℝ)).coeff k := by
          rw [Polynomial.coeff_mul]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Polynomial.coeff_C_mul]
        rw [hsum_rhs] at hmul_lim
        refine hmul_lim.congr' (Eventually.of_forall fun N => ?_)
        dsimp only [A_seq]; rw [Polynomial.coeff_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Polynomial.coeff_C_mul]
      exact ((hA_lim.mul_const (B.coeff k)).div_const (Nat.choose d k : ℝ))
    exact hurwitz_poly_of_coeff_tendsto
      (fun N => Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by simp [szegoComp_coeff, not_le.mpr hj])
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by simp [szegoComp_coeff, not_le.mpr hj])
      hne hcoeff_lim (Eventually.of_forall hAN_hyp)

theorem szegoComp_hyperbolic_of_allPos {d : ℕ} {A B : Polynomial ℝ}
    (hA_hyp : IsHyperbolicRealPoly A) (hB_hyp : IsHyperbolicRealPoly B)
    (hA_deg : A.natDegree ≤ d) (hB_deg : B.natDegree ≤ d)
    (hA_pos : ∀ r : ℝ, A.eval r = 0 → 0 ≤ r) (hne : szegoComp d A B ≠ 0) :
    IsHyperbolicRealPoly (szegoComp d A B) := by
  have hcomp_eq : szegoComp d (A.comp (-Polynomial.X)) B = (szegoComp d A B).comp (-Polynomial.X) := by
    ext k; simp only [szegoComp_coeff, comp_neg_X_coeff]; split_ifs <;> ring
  have hA'_neg : ∀ r : ℝ, (A.comp (-Polynomial.X)).eval r = 0 → r ≤ 0 := fun r hr => by
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hr; linarith [hA_pos (-r) hr]
  have hid : ∀ P : Polynomial ℝ, (P.comp (-Polynomial.X)).comp (-Polynomial.X) = P := fun P => by
    ext k; rw [comp_neg_X_coeff, comp_neg_X_coeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hne' : szegoComp d (A.comp (-Polynomial.X)) B ≠ 0 := fun h0 => hne (by
    rw [hcomp_eq] at h0; have := congrArg (fun T : Polynomial ℝ => T.comp (-Polynomial.X)) h0
    rwa [hid, Polynomial.zero_comp] at this)
  have hres := szegoComp_hyperbolic_of_allNeg (comp_neg_X_hyperbolic hA_hyp) hB_hyp
    ((comp_neg_X_natDegree A).symm ▸ hA_deg) hB_deg hA'_neg hne'
  rw [hcomp_eq] at hres; rw [← hid (szegoComp d A B)]; exact comp_neg_X_hyperbolic hres

end

#print axioms polarDeriv_preserves_noUpperRoots
#print axioms szegoComp_hyperbolic_of_allNeg
#print axioms szegoComp_hyperbolic_of_allPos

end ExactFlickerTheorem.RiemannHypothesis.Research.PolarDerivAndSzegoEngine
