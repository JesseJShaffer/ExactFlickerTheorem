module

public import RiemannHypothesis.Research.PolyaChebyshevMomentEngine
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ParametricLogConcaveTuranEngine

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine

@[expose] public section

/-!
# `GRH25.2a` — Parametric `L''' ≤ 0` & Infinite Hyperbolic-Gaussian Turán Engine

Formalizes the universal parametric `L''' ≤ 0` and all-`n` degree-2 Turán hyperbolicity engines:
1. `kernel_all_n_turan_of_radial_logDeriv_ineq`: radial differential inequality
   `∀ u > 0, u * L''(u) ≤ L'(u)` implies `All-n` deg-2 Turán + `jensenPoly γ 2 n` hyperbolicity.
2. `kernel_all_n_turan_of_log_deriv3_nonpos`: `L'(0) = 0` + `L''' ≤ 0` implies `All-n` deg-2 Turán.
3. `log_deriv3_product_closure_all_n_turan`: weighted finite log-product closure `∏ (Φ_i u)^(p_i)`.
4. `cosh_gaussian_infinite_family_all_n_turan`: infinite 2-parameter family
   `exp (-c * (cosh (2 * u) - 1) - a * u^2)` (`∀ c > 0, ∀ a ≥ 0`).
-/

-- ============================================================================
-- SECTION 1: RADIAL LOG-DERIVATIVE & `L''' ≤ 0` → ALL-`n` TURÁN ENGINES
-- ============================================================================

/-- If a positive `C¹` rapidly decaying kernel `Φ` on `(0, ∞)` has `L₁(u) := Φ'(u) / Φ(u)`
    differentiable with derivative `L₂(u)` satisfying `u * L₂(u) ≤ L₁(u)` on `(0, ∞)`, then
    `F(u) = -Φ'(u) / (u * Φ(u))` is monotone nondecreasing on `(0, ∞)`, yielding all-`n`
    degree-2 Turán hyperbolicity. -/
theorem kernel_all_n_turan_of_radial_logDeriv_ineq
    {Φ Φ' L2 : ℝ → ℝ}
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u)
    (hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hderiv2 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => Φ' t / Φ t) (L2 u) u)
    (hineq : ∀ u ∈ Set.Ioi (0 : ℝ), u * L2 u ≤ Φ' u / Φ u)
    (hint_mom : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k) * Φ u) (Set.Ioi 0))
    (hint_der : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0))
    (htend : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0)) (n : ℕ) :
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have hF_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(Φ' t / Φ t) / t) ((Φ' u / Φ u - u * L2 u) / u ^ 2) u := fun u hu => by
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have hq : HasDerivAt (fun t : ℝ => -(Φ' t / Φ t)) (-L2 u) u := (hderiv2 u hu).neg
    refine (hq.div (hasDerivAt_id u) hu_ne).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hu_ne]; ring
  have hF_eq : ∀ u ∈ Set.Ioi (0 : ℝ), -(Φ' u / Φ u) / u = -Φ' u / (u * Φ u) := fun u hu => by
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have hΦ_ne : Φ u ≠ 0 := (hpos u hu).ne'
    field_simp [hu_ne, hΦ_ne]
  have hmono_aux : MonotoneOn (fun t : ℝ => -(Φ' t / Φ t) / t) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hF_deriv u hu).continuousAt)
      (fun u hu => (hF_deriv u (by simpa [interior_Ioi] using hu)).differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu_mem : u ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hu
        rw [(hF_deriv u hu_mem).deriv]
        exact div_nonneg (sub_nonneg.mpr (hineq u hu_mem)) (sq_nonneg u)
  have hmono : MonotoneOn (fun u : ℝ => -Φ' u / (u * Φ u)) (Set.Ioi 0) := fun a ha b hb hab => by
    dsimp only; rw [← hF_eq a ha, ← hF_eq b hb]; exact hmono_aux ha hb hab
  exact turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone
    hpos hcont0 hderiv hint_mom hint_der htend hmono n

/-- If `Φ` satisfies `Φ'(0) = 0`, `L₁ = Φ'/Φ` is continuous at `0⁺`, `L'' = L₂`, `L''' = L₃ ≤ 0` on
    `(0, ∞)`, and rapid moment decay holds, then `L₂` is antitone on `(0, ∞)` and MVT yields
    `u * L₂(u) ≤ Φ'(u)/Φ(u)`, giving all-`n` degree-2 Turán hyperbolicity. -/
theorem kernel_all_n_turan_of_log_deriv3_nonpos
    {Φ Φ' L2 L3 : ℝ → ℝ}
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u)
    (hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hΦ'_0 : Φ' 0 = 0)
    (hL1_cont0 : ContinuousWithinAt (fun t : ℝ => Φ' t / Φ t) (Set.Ici 0) 0)
    (hderiv2 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => Φ' t / Φ t) (L2 u) u)
    (hderiv3 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt L2 (L3 u) u)
    (hL3_nonpos : ∀ u ∈ Set.Ioi (0 : ℝ), L3 u ≤ 0)
    (hint_mom : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k) * Φ u) (Set.Ioi 0))
    (hint_der : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0))
    (htend : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0)) (n : ℕ) :
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have hL2_anti : AntitoneOn L2 (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (continuousOn_of_forall_continuousAt fun u hu => (hderiv3 u hu).continuousAt)
      (fun u hu => (hderiv3 u (by simpa [interior_Ioi] using hu)).differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu_mem : u ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hu
        rw [(hderiv3 u hu_mem).deriv]; exact hL3_nonpos u hu_mem
  have hineq : ∀ u ∈ Set.Ioi (0 : ℝ), u * L2 u ≤ Φ' u / Φ u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hcont_Icc : ContinuousOn (fun t : ℝ => Φ' t / Φ t) (Set.Icc 0 u) := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact hL1_cont0.mono Set.Icc_subset_Ici_self
      · exact (hderiv2 t ht_pos).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => Φ' t / Φ t) L2 hu_pos
      hcont_Icc (fun t ht => hderiv2 t ht.1)
    rw [hΦ'_0, zero_div, sub_zero, sub_zero] at hξ_eq
    have hle : L2 u ≤ (Φ' u / Φ u) / u := hξ_eq ▸ hL2_anti hξ_mem.1 hu_pos hξ_mem.2.le
    have hmul := mul_le_mul_of_nonneg_left hle hu_pos.le
    rwa [mul_div_cancel₀ _ hu_pos.ne'] at hmul
  exact kernel_all_n_turan_of_radial_logDeriv_ineq hpos hcont0 hderiv hderiv2 hineq
    hint_mom hint_der htend n

-- ============================================================================
-- SECTION 2: WEIGHTED FINITE PRODUCT CLOSURE (`∏ Φ_i(u)^{p_i}`)
-- ============================================================================

/-- Weighted finite log-product kernel `∏_{i ∈ s} (Φ i u)^(p i)`. -/
noncomputable def weightedKernelProd {ι : Type*} (s : Finset ι) (p : ι → ℝ) (Φ : ι → ℝ → ℝ)
    (u : ℝ) : ℝ :=
  ∏ i ∈ s, (Φ i u) ^ (p i)

/-- Explicit logarithmic first derivative `Ψ'(u) = Ψ(u) * ∑_{i ∈ s} p i * (Φ'_i(u) / Φ_i(u))`. -/
noncomputable def weightedKernelProdDeriv {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (Φ Φ' : ι → ℝ → ℝ) (u : ℝ) : ℝ :=
  weightedKernelProd s p Φ u * ∑ i ∈ s, p i * (Φ' i u / Φ i u)

private theorem continuousWithinAt_finset_prod' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousWithinAt (f i) S x) :
    ContinuousWithinAt (fun t => ∏ i ∈ s, f i t) S x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuousWithinAt_const
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun y : ℝ => f a y * ∏ i ∈ t, f i y) = fun y : ℝ => ∏ i ∈ insert a t, f i y :=
      funext fun y => (Finset.prod_insert (f := fun i => f i y) ha).symm
    exact hfun ▸ h1.mul h2

private theorem continuousWithinAt_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContinuousWithinAt (f i) S x) :
    ContinuousWithinAt (fun t => ∑ i ∈ s, f i t) S x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousWithinAt_const
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun y : ℝ => f a y + ∑ i ∈ t, f i y) = fun y : ℝ => ∑ i ∈ insert a t, f i y :=
      funext fun y => (Finset.sum_insert (f := fun i => f i y) ha).symm
    exact hfun ▸ h1.add h2

private theorem continuousOn_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t => ∑ i ∈ s, f i t) S := fun x hx =>
  continuousWithinAt_finset_sum' s fun i hi => hf i hi x hx

private theorem finset_prod_le_prod_nonneg' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hnn : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_rfl]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hnn a (Finset.mem_insert_self a t)
    have ht_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hnn i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hle a (Finset.mem_insert_self a t))
      (ih (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      ht_nn (le_trans ha_nn (hle a (Finset.mem_insert_self a t)))

private theorem hasDerivAt_finset_prod_logScale {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} {c : ι → ℝ} {u : ℝ}
    (hd : ∀ i ∈ s, HasDerivAt (g i) (g i u * c i) u) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ s, g i t) ((∏ i ∈ s, g i u) * ∑ i ∈ s, c i) u := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]; exact hasDerivAt_const u (1 : ℝ)
  | @insert a t ha ih =>
    have hda := hd a (Finset.mem_insert_self a t)
    have ih' := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    have hcongr : (fun y : ℝ => g a y * ∏ i ∈ t, g i y) = fun y : ℝ => ∏ i ∈ insert a t, g i y := by
      funext y; exact (Finset.prod_insert (f := fun i => g i y) ha).symm
    rw [← hcongr]
    refine (hda.mul ih').congr_deriv ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha]; ring

private theorem integrableOn_pow_mul_exp_neg_two_Ioi (m : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-2 * u)) (Set.Ioi 0) ∧
    Tendsto (fun u : ℝ => u ^ m * Real.exp (-2 * u)) atTop (𝓝 0) := by
  have hdom : ∀ u : ℝ, 0 ≤ u → u ^ m * Real.exp (-2 * u) ≤ (Nat.factorial m : ℝ) * Real.exp (-u) :=
    fun u hu => by
      have hp := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
        (Real.pow_div_factorial_le_exp u hu m)
      have h1 : u ^ m * Real.exp (-2 * u) ≤ ((Nat.factorial m : ℝ) * Real.exp u) * Real.exp (-2 * u) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      refine h1.trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hcont : Continuous (fun u : ℝ => u ^ m * Real.exp (-2 * u)) := by fun_prop
  have hint : IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-2 * u)) (Set.Ioi 0) := by
    refine (hint_e.const_mul (Nat.factorial m : ℝ)).mono'
      (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 _) (Real.exp_pos _).le)]
    exact hdom u hu0
  have htend : Tendsto (fun u : ℝ => u ^ m * Real.exp (-2 * u)) atTop (𝓝 0) :=
    squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (Real.exp_pos _).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hdom u hu)
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (Nat.factorial m : ℝ))
  exact ⟨hint, htend⟩

/-- **Weighted Log-Product Closure Theorem:**
    Every nonnegative-exponent weighted product `Ψ(u) = ∏_{i ∈ s} (Φ_i(u))^{p_i}` of kernels
    satisfying `L'_i(0) = 0`, `L'''_i ≤ 0`, boundedness on `(0, ∞)`, exponential growth control on
    `|Φ'_i / Φ_i|`, and arbitrary-rate exponential decay on at least one active factor `i₀ ∈ s`
    (`0 < p_{i₀}`) inherits `L'_Ψ(0) = 0`, `L'''_Ψ ≤ 0`, rapid decay, and all-`n` degree-2 Turán
    hyperbolicity unconditionally. -/
theorem log_deriv3_product_closure_all_n_turan
    {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (Φ Φ' L2 L3 : ι → ℝ → ℝ)
    (hpos : ∀ i ∈ s, ∀ u ∈ Set.Ici (0 : ℝ), 0 < Φ i u)
    (hcont0 : ∀ i ∈ s, ContinuousWithinAt (Φ i) (Set.Ici 0) 0)
    (hderiv : ∀ i ∈ s, ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (Φ i) (Φ' i u) u)
    (hΦ'_0 : ∀ i ∈ s, Φ' i 0 = 0)
    (hL1_cont0 : ∀ i ∈ s, ContinuousWithinAt (fun t : ℝ => Φ' i t / Φ i t) (Set.Ici 0) 0)
    (hderiv2 : ∀ i ∈ s, ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => Φ' i t / Φ i t) (L2 i u) u)
    (hderiv3 : ∀ i ∈ s, ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (L2 i) (L3 i u) u)
    (hL3_nonpos : ∀ i ∈ s, ∀ u ∈ Set.Ioi (0 : ℝ), L3 i u ≤ 0)
    (hbound : ∀ i ∈ s, ∃ M ≥ 0, ∀ u ∈ Set.Ioi (0 : ℝ), Φ i u ≤ M)
    (hlog_d_bound : ∀ i ∈ s, ∃ A M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Ioi (0 : ℝ),
      |Φ' i u / Φ i u| ≤ M * Real.exp (A * u))
    (hfast_decay : ∃ i₀ ∈ s, 0 < p i₀ ∧ ∀ r > 0, ∃ M ≥ 0, ∀ u ∈ Set.Ioi (0 : ℝ),
      Φ i₀ u ≤ M * Real.exp (-r * u)) (n : ℕ) :
    let Ψ := weightedKernelProd s p Φ
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Ψ u
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  let Ψ := weightedKernelProd s p Φ
  let Ψ' := weightedKernelProdDeriv s p Φ Φ'
  let L2Ψ : ℝ → ℝ := fun u => ∑ i ∈ s, p i * L2 i u
  let L3Ψ : ℝ → ℝ := fun u => ∑ i ∈ s, p i * L3 i u
  have hΨ_pos_ici : ∀ u ∈ Set.Ici (0 : ℝ), 0 < Ψ u := fun u hu =>
    Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (hpos i hi u hu) (p i)
  have hΨ_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Ψ u := fun u hu => hΨ_pos_ici u (Set.mem_Ioi.mp hu).le
  have hΨ_cont0 : ContinuousWithinAt Ψ (Set.Ici 0) 0 := by
    have hfac : ∀ i ∈ s, ContinuousWithinAt (fun t : ℝ => (Φ i t) ^ (p i)) (Set.Ici 0) 0 := fun i hi => by
      have harg : ContinuousWithinAt (fun t : ℝ => p i * Real.log (Φ i t)) (Set.Ici 0) 0 :=
        continuousWithinAt_const.mul ((hcont0 i hi).log (hpos i hi 0 le_rfl).ne')
      have h_exp : ContinuousWithinAt (fun t : ℝ => Real.exp (p i * Real.log (Φ i t))) (Set.Ici 0) 0 :=
        Real.continuous_exp.continuousAt.comp_continuousWithinAt harg
      exact h_exp.congr
        (fun t ht => by rw [Real.rpow_def_of_pos (hpos i hi t ht), mul_comm])
        (by rw [Real.rpow_def_of_pos (hpos i hi 0 le_rfl), mul_comm])
    exact continuousWithinAt_finset_prod' s hfac
  have hΨ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Ψ (Ψ' u) u := fun u hu => by
    have hfac : ∀ i ∈ s, HasDerivAt (fun t : ℝ => (Φ i t) ^ (p i))
        ((Φ i u) ^ (p i) * (p i * (Φ' i u / Φ i u))) u := fun i hi => by
      have hpos_u : 0 < Φ i u := hpos i hi u (Set.mem_Ioi.mp hu).le
      have h_exp : HasDerivAt (fun t : ℝ => Real.exp (p i * Real.log (Φ i t)))
          (Real.exp (p i * Real.log (Φ i u)) * (p i * (Φ' i u / Φ i u))) u :=
        (((hderiv i hi u hu).log hpos_u.ne').const_mul (p i)).exp
      rw [← mul_comm (Real.log (Φ i u)) (p i), ← Real.rpow_def_of_pos hpos_u] at h_exp
      have hev : (fun t : ℝ => (Φ i t) ^ (p i)) =ᶠ[𝓝 u]
          fun t : ℝ => Real.exp (p i * Real.log (Φ i t)) := by
        filter_upwards [(hderiv i hi u hu).continuousAt.eventually (lt_mem_nhds hpos_u)] with t ht
        rw [Real.rpow_def_of_pos ht, mul_comm]
      exact h_exp.congr_of_eventuallyEq hev
    exact hasDerivAt_finset_prod_logScale s hfac
  have hΨ'_0 : Ψ' 0 = 0 := by
    dsimp only [Ψ']; unfold weightedKernelProdDeriv
    have hsum0 : (∑ i ∈ s, p i * (Φ' i 0 / Φ i 0)) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp only [hΦ'_0 i hi, zero_div, mul_zero]
    rw [hsum0, mul_zero]
  have hlog_eq : ∀ t ∈ Set.Ici (0 : ℝ), Ψ' t / Ψ t = ∑ i ∈ s, p i * (Φ' i t / Φ i t) := fun t ht => by
    dsimp only [Ψ', Ψ]; unfold weightedKernelProdDeriv
    rw [mul_div_cancel_left₀ _ (hΨ_pos_ici t ht).ne']
  have hL1_cont0 : ContinuousWithinAt (fun t : ℝ => Ψ' t / Ψ t) (Set.Ici 0) 0 :=
    (continuousWithinAt_finset_sum' s fun i hi => continuousWithinAt_const.mul (hL1_cont0 i hi)).congr
      hlog_eq (hlog_eq 0 le_rfl)
  have hderiv2Ψ : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => Ψ' t / Ψ t) (L2Ψ u) u := fun u hu => by
    have hev : (fun t : ℝ => Ψ' t / Ψ t) =ᶠ[𝓝 u] fun t : ℝ => ∑ i ∈ s, p i * (Φ' i t / Φ i t) := by
      filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp hu)] with t ht
      exact hlog_eq t (Set.mem_Ioi.mp ht).le
    exact (HasDerivAt.fun_sum fun i hi => (hderiv2 i hi u hu).const_mul (p i)).congr_of_eventuallyEq hev
  have hderiv3Ψ : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt L2Ψ (L3Ψ u) u := fun u hu =>
    HasDerivAt.fun_sum fun i hi => (hderiv3 i hi u hu).const_mul (p i)
  have hL3Ψ_np : ∀ u ∈ Set.Ioi (0 : ℝ), L3Ψ u ≤ 0 := fun u hu =>
    Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hp i hi) (hL3_nonpos i hi u hu)
  obtain ⟨i₀, hi₀, hp₀_pos, hdec⟩ := hfast_decay
  have hlog_ex : ∀ i : ι, ∃ A M : ℝ, 0 ≤ M ∧ (i ∈ s → ∀ u ∈ Set.Ioi (0 : ℝ), |Φ' i u / Φ i u| ≤ M * Real.exp (A * u)) := fun i =>
    if hi : i ∈ s then
      let ⟨A, M, hM, hbd⟩ := hlog_d_bound i hi
      ⟨A, M, hM, fun _ => hbd⟩
    else ⟨0, 0, le_rfl, fun h => absurd h hi⟩
  choose A_fun M_fun hM_nn hlog_bd using hlog_ex
  have hbd_ex : ∀ i : ι, ∃ B : ℝ, 0 ≤ B ∧ (i ∈ s → ∀ u ∈ Set.Ioi (0 : ℝ), Φ i u ≤ B) := fun i =>
    if hi : i ∈ s then
      let ⟨B, hB, hbd⟩ := hbound i hi
      ⟨B, hB, fun _ => hbd⟩
    else ⟨0, le_rfl, fun h => absurd h hi⟩
  choose B_fun hB_nn hB_bd using hbd_ex
  let A_max : ℝ := ∑ i ∈ s, max 0 (A_fun i)
  have hA_le : ∀ i ∈ s, A_fun i ≤ A_max := fun i hi =>
    (le_max_right 0 (A_fun i)).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (A_fun j)) hi)
  let K_der : ℝ := ∑ i ∈ s, p i * M_fun i
  have hK_der_nn : 0 ≤ K_der := Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (hM_nn i)
  have hlog_sum_bd : ∀ u ∈ Set.Ioi (0 : ℝ),
      |∑ i ∈ s, p i * (Φ' i u / Φ i u)| ≤ K_der * Real.exp (A_max * u) := fun u hu => by
    calc |∑ i ∈ s, p i * (Φ' i u / Φ i u)|
        ≤ ∑ i ∈ s, |p i * (Φ' i u / Φ i u)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, p i * |Φ' i u / Φ i u| := by
          refine Finset.sum_congr rfl fun i hi => ?_; rw [abs_mul, abs_of_nonneg (hp i hi)]
      _ ≤ ∑ i ∈ s, p i * (M_fun i * Real.exp (A_max * u)) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
          exact (hlog_bd i hi u hu).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hA_le i hi) (Set.mem_Ioi.mp hu).le))
            (hM_nn i))
      _ = K_der * Real.exp (A_max * u) := by
          dsimp only [K_der]; simp only [← mul_assoc]; rw [← Finset.sum_mul]
  let r : ℝ := (A_max + 2) / p i₀
  have hA_max_nn : 0 ≤ A_max := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hr_pos : 0 < r := div_pos (by linarith) hp₀_pos
  obtain ⟨M₀, hM₀_nn, hM₀_bd⟩ := hdec r hr_pos
  let B_prod : ℝ := ∏ i ∈ s.erase i₀, (B_fun i) ^ (p i)
  have hB_prod_nn : 0 ≤ B_prod := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hB_nn i) (p i)
  let C_Ψ : ℝ := M₀ ^ (p i₀) * B_prod
  have hC_Ψ_nn : 0 ≤ C_Ψ := mul_nonneg (Real.rpow_nonneg hM₀_nn (p i₀)) hB_prod_nn
  have hΨ_decay : ∀ u ∈ Set.Ioi (0 : ℝ), Ψ u ≤ C_Ψ * Real.exp (-(A_max + 2) * u) := fun u hu => by
    have hu_nn : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hsplit : Ψ u = (Φ i₀ u) ^ (p i₀) * ∏ i ∈ s.erase i₀, (Φ i u) ^ (p i) :=
      (Finset.mul_prod_erase s (fun i => (Φ i u) ^ (p i)) hi₀).symm
    have hfac₀ : (Φ i₀ u) ^ (p i₀) ≤ M₀ ^ (p i₀) * Real.exp (-(A_max + 2) * u) := by
      have h1 : (Φ i₀ u) ^ (p i₀) ≤ (M₀ * Real.exp (-r * u)) ^ (p i₀) :=
        Real.rpow_le_rpow (hpos i₀ hi₀ u hu_nn).le (hM₀_bd u hu) hp₀_pos.le
      rw [Real.mul_rpow hM₀_nn (Real.exp_pos _).le,
        Real.rpow_def_of_pos (Real.exp_pos (-r * u)), Real.log_exp] at h1
      have harg : -r * u * p i₀ = -(A_max + 2) * u := by dsimp only [r]; field_simp [hp₀_pos.ne']
      rwa [harg] at h1
    have hrest : (∏ i ∈ s.erase i₀, (Φ i u) ^ (p i)) ≤ B_prod :=
      finset_prod_le_prod_nonneg' (s.erase i₀)
        (fun i hi => Real.rpow_nonneg (hpos i (Finset.mem_of_mem_erase hi) u hu_nn).le (p i))
        (fun i hi => by
          have his := Finset.mem_of_mem_erase hi
          exact Real.rpow_le_rpow (hpos i his u hu_nn).le (hB_bd i his u hu) (hp i his))
    rw [hsplit]
    calc (Φ i₀ u) ^ (p i₀) * ∏ i ∈ s.erase i₀, (Φ i u) ^ (p i)
        ≤ (M₀ ^ (p i₀) * Real.exp (-(A_max + 2) * u)) * B_prod :=
          mul_le_mul hfac₀ hrest
            (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hpos i (Finset.mem_of_mem_erase hi) u hu_nn).le (p i))
            (by positivity)
      _ = C_Ψ * Real.exp (-(A_max + 2) * u) := by dsimp only [C_Ψ]; ring
  have hΨ_cont_ioi : ContinuousOn Ψ (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hΨ_deriv u hu).continuousAt
  have hΨ'_cont_ioi : ContinuousOn Ψ' (Set.Ioi 0) := by
    dsimp only [Ψ']; unfold weightedKernelProdDeriv
    refine hΨ_cont_ioi.mul (continuousOn_finset_sum' s fun i hi => continuousOn_const.mul ?_)
    exact continuousOn_of_forall_continuousAt fun u hu => (hderiv2 i hi u hu).continuousAt
  have hint_mom : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k) * Ψ u) (Set.Ioi 0) := fun k => by
    refine ((integrableOn_pow_mul_exp_neg_two_Ioi (2 * k)).1.const_mul C_Ψ).mono'
      (((continuous_pow (2 * k)).continuousOn.mul hΨ_cont_ioi).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu_nn : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu_nn _) (hΨ_pos u hu).le)]
    have hexp_le : Real.exp (-(A_max + 2) * u) ≤ Real.exp (-2 * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc u ^ (2 * k) * Ψ u ≤ u ^ (2 * k) * (C_Ψ * Real.exp (-(A_max + 2) * u)) :=
          mul_le_mul_of_nonneg_left (hΨ_decay u hu) (pow_nonneg hu_nn _)
      _ ≤ u ^ (2 * k) * (C_Ψ * Real.exp (-2 * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC_Ψ_nn) (pow_nonneg hu_nn _)
      _ = C_Ψ * (u ^ (2 * k) * Real.exp (-2 * u)) := by ring
  have hint_der : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k + 1) * Ψ' u) (Set.Ioi 0) := fun k => by
    refine ((integrableOn_pow_mul_exp_neg_two_Ioi (2 * k + 1)).1.const_mul (C_Ψ * K_der)).mono'
      (((continuous_pow (2 * k + 1)).continuousOn.mul hΨ'_cont_ioi).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu_nn : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu_nn _)]
    have hder_bd : |Ψ' u| ≤ (C_Ψ * Real.exp (-(A_max + 2) * u)) * (K_der * Real.exp (A_max * u)) := by
      dsimp only [Ψ']; unfold weightedKernelProdDeriv
      rw [abs_mul, abs_of_pos (hΨ_pos u hu)]
      exact mul_le_mul (hΨ_decay u hu) (hlog_sum_bd u hu) (abs_nonneg _) (by positivity)
    have hprod_eq : (C_Ψ * Real.exp (-(A_max + 2) * u)) * (K_der * Real.exp (A_max * u)) =
        C_Ψ * K_der * Real.exp (-2 * u) := by
      calc (C_Ψ * Real.exp (-(A_max + 2) * u)) * (K_der * Real.exp (A_max * u))
          = C_Ψ * K_der * (Real.exp (-(A_max + 2) * u) * Real.exp (A_max * u)) := by ring
        _ = C_Ψ * K_der * Real.exp (-2 * u) := by rw [← Real.exp_add]; congr 2; ring
    calc u ^ (2 * k + 1) * |Ψ' u|
        ≤ u ^ (2 * k + 1) * (C_Ψ * K_der * Real.exp (-2 * u)) :=
          mul_le_mul_of_nonneg_left (hder_bd.trans_eq hprod_eq) (pow_nonneg hu_nn _)
      _ = C_Ψ * K_der * (u ^ (2 * k + 1) * Real.exp (-2 * u)) := by ring
  have htend : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Ψ u) atTop (𝓝 0) := fun k => by
    refine squeeze_zero'
      ((eventually_gt_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu.le _) (hΨ_pos u hu).le)
      ((eventually_gt_atTop (0 : ℝ)).mono fun u hu => by
        have hexp_le : Real.exp (-(A_max + 2) * u) ≤ Real.exp (-2 * u) :=
          Real.exp_le_exp.mpr (by nlinarith [hu.le])
        calc u ^ (2 * k + 1) * Ψ u ≤ u ^ (2 * k + 1) * (C_Ψ * Real.exp (-(A_max + 2) * u)) :=
              mul_le_mul_of_nonneg_left (hΨ_decay u hu) (pow_nonneg hu.le _)
          _ ≤ u ^ (2 * k + 1) * (C_Ψ * Real.exp (-2 * u)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC_Ψ_nn) (pow_nonneg hu.le _)
          _ = C_Ψ * (u ^ (2 * k + 1) * Real.exp (-2 * u)) := by ring)
      (by simpa using (integrableOn_pow_mul_exp_neg_two_Ioi (2 * k + 1)).2.const_mul C_Ψ)
  exact kernel_all_n_turan_of_log_deriv3_nonpos hΨ_pos hΨ_cont0 hΨ_deriv hΨ'_0
    hL1_cont0 hderiv2Ψ hderiv3Ψ hL3Ψ_np hint_mom hint_der htend n

-- ============================================================================
-- SECTION 3: 2-PARAMETER HYPERBOLIC-GAUSSIAN FAMILY (`c > 0, a ≥ 0`)
-- ============================================================================

/-- 2-parameter hyperbolic-Gaussian kernel `exp (-c * (cosh (2 * u) - 1) - a * u^2)`. -/
noncomputable def coshGaussKernel (c a u : ℝ) : ℝ :=
  Real.exp (-c * (Real.cosh (2 * u) - 1) - a * u ^ 2)

theorem sq_le_cosh_two_sub_one (u : ℝ) : u ^ 2 ≤ Real.cosh (2 * u) - 1 := by
  have hkey : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ Real.cosh (2 * t) - 1 := fun t ht => by
    have h1 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * t) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h1
    have h2 : 1 - 2 * t ≤ Real.exp (-(2 * t)) := by
      have hh := Real.add_one_le_exp (-(2 * t))
      linarith
    rw [Real.cosh_eq]; linarith
  rcases le_total 0 u with hu | hu
  · exact hkey u hu
  · have h := hkey (-u) (by linarith)
    rw [mul_neg, Real.cosh_neg] at h; linarith [show (-u) ^ 2 = u ^ 2 by ring]

theorem sinh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have h : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem abs_sinh_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : |Real.sinh t| ≤ Real.exp t := by
  rw [abs_of_nonneg (sinh_nonneg_of_nonneg ht), Real.sinh_eq]
  have hpos_e : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hle_e : 1 ≤ Real.exp t := Real.one_le_exp ht
  linarith

/-- **2-Parameter Hyperbolic-Gaussian `L''' ≤ 0` & Decay Package (`∀ c > 0, ∀ a ≥ 0`):**
    Satisfies `L'(0) = 0`, `L'''(u) = -8 * c * sinh(2u) ≤ 0`, global boundedness `Φ ≤ 1`,
    linear-exponential `|L'|` bound, and arbitrary-rate exponential decay (`∀ r > 0`). -/
theorem coshGaussKernel_pos_derivs_and_bounds {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    let Φ := coshGaussKernel c a
    let Φ' : ℝ → ℝ := fun u => (-2 * c * Real.sinh (2 * u) - 2 * a * u) * Φ u
    let L2 : ℝ → ℝ := fun u => -4 * c * Real.cosh (2 * u) - 2 * a
    let L3 : ℝ → ℝ := fun u => -8 * c * Real.sinh (2 * u)
    (∀ u : ℝ, 0 < Φ u) ∧ Continuous Φ ∧ Φ' 0 = 0 ∧
    (∀ u : ℝ, HasDerivAt Φ (Φ' u) u) ∧
    (∀ u : ℝ, HasDerivAt (fun t : ℝ => Φ' t / Φ t) (L2 u) u) ∧
    (∀ u : ℝ, HasDerivAt L2 (L3 u) u) ∧
    (∀ u : ℝ, 0 ≤ u → L3 u ≤ 0) ∧
    (∀ u : ℝ, Φ u ≤ 1) ∧
    (∀ u : ℝ, 0 ≤ u → |Φ' u / Φ u| ≤ (2 * c + 2 * a) * Real.exp (2 * u)) ∧
    (∀ r : ℝ, 0 < r → ∀ u : ℝ, 0 ≤ u → Φ u ≤ Real.exp (r ^ 2 / (4 * c)) * Real.exp (-r * u)) := by
  intro Φ Φ' L2 L3
  have hpos : ∀ u : ℝ, 0 < Φ u := fun u => Real.exp_pos _
  have hderiv : ∀ u : ℝ, HasDerivAt Φ (Φ' u) u := fun u => by
    have hch : HasDerivAt (fun t : ℝ => -c * (Real.cosh (2 * t) - 1) - a * t ^ 2)
        (-2 * c * Real.sinh (2 * u) - 2 * a * u) u := by
      have h1 : HasDerivAt (fun t : ℝ => Real.cosh (2 * t) - 1) (2 * Real.sinh (2 * u)) u :=
        (((Real.hasDerivAt_cosh (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2)).sub_const 1).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun t : ℝ => a * t ^ 2) (2 * a * u) u :=
        ((hasDerivAt_pow 2 u).const_mul a).congr_deriv (by ring)
      exact ((h1.const_mul (-c)).sub h2).congr_deriv (by ring)
    refine hch.exp.congr_deriv ?_
    dsimp only [Φ', Φ, coshGaussKernel]; ring
  have hcont : Continuous Φ := continuous_iff_continuousAt.mpr fun u => (hderiv u).continuousAt
  have hΦ'_0 : Φ' 0 = 0 := by dsimp only [Φ']; simp [Real.sinh_zero]
  have hL1_eq : ∀ t : ℝ, Φ' t / Φ t = -2 * c * Real.sinh (2 * t) - 2 * a * t := fun t => by
    dsimp only [Φ']; rw [mul_div_cancel_right₀ _ (hpos t).ne']
  have hd2 : ∀ u : ℝ, HasDerivAt (fun t : ℝ => Φ' t / Φ t) (L2 u) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => -2 * c * Real.sinh (2 * t) - 2 * a * t) (L2 u) u := by
      have hs : HasDerivAt (fun t : ℝ => Real.sinh (2 * t)) (2 * Real.cosh (2 * u)) u :=
        ((Real.hasDerivAt_sinh (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2)).congr_deriv (by ring)
      have hl : HasDerivAt (fun t : ℝ => 2 * a * t) (2 * a) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * a)
      exact ((hs.const_mul (-2 * c)).sub hl).congr_deriv (by dsimp only [L2]; ring)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hL1_eq)
  have hd3 : ∀ u : ℝ, HasDerivAt L2 (L3 u) u := fun u => by
    have hc2 : HasDerivAt (fun t : ℝ => Real.cosh (2 * t)) (2 * Real.sinh (2 * u)) u :=
      ((Real.hasDerivAt_cosh (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2)).congr_deriv (by ring)
    exact ((hc2.const_mul (-4 * c)).sub_const (2 * a)).congr_deriv (by dsimp only [L3]; ring)
  have hL3_np : ∀ u : ℝ, 0 ≤ u → L3 u ≤ 0 := fun u hu =>
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sinh_nonneg_of_nonneg (by linarith))
  have hbd1 : ∀ u : ℝ, Φ u ≤ 1 := fun u => by
    dsimp only [Φ]; unfold coshGaussKernel; rw [Real.exp_le_one_iff]
    have hsq := sq_le_cosh_two_sub_one u
    nlinarith [sq_nonneg u]
  have hL1_bd : ∀ u : ℝ, 0 ≤ u → |Φ' u / Φ u| ≤ (2 * c + 2 * a) * Real.exp (2 * u) := fun u hu => by
    rw [hL1_eq u]
    have hsh : |Real.sinh (2 * u)| ≤ Real.exp (2 * u) := abs_sinh_le_exp_of_nonneg (by linarith)
    have hu_le : u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    calc |-2 * c * Real.sinh (2 * u) - 2 * a * u|
        ≤ |-2 * c * Real.sinh (2 * u)| + |2 * a * u| := abs_sub _ _
      _ = 2 * c * |Real.sinh (2 * u)| + 2 * a * u := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hc, abs_of_nonneg (by positivity : 0 ≤ 2 * a * u), mul_assoc]
      _ ≤ 2 * c * Real.exp (2 * u) + 2 * a * Real.exp (2 * u) := by nlinarith
      _ = (2 * c + 2 * a) * Real.exp (2 * u) := by ring
  have hdec : ∀ r : ℝ, 0 < r → ∀ u : ℝ, 0 ≤ u →
      Φ u ≤ Real.exp (r ^ 2 / (4 * c)) * Real.exp (-r * u) := fun r _ u hu => by
    dsimp only [Φ]; unfold coshGaussKernel
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsq := sq_le_cosh_two_sub_one u
    have hcomp : 0 ≤ c * (u - r / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hquad : c * u ^ 2 ≥ r * u - r ^ 2 / (4 * c) := by
      have hid : c * (u - r / (2 * c)) ^ 2 = c * u ^ 2 - r * u + r ^ 2 / (4 * c) := by
        field_simp [hc.ne']; ring
      linarith
    nlinarith [sq_nonneg u]
  exact ⟨hpos, hcont, hΦ'_0, hderiv, hd2, hd3, hL3_np, hbd1, hL1_bd, hdec⟩

/-- **Infinite 2-Parameter Hyperbolic-Gaussian All-`n` Turán Hyperbolicity Theorem:**
    For EVERY `c > 0`, EVERY `a ≥ 0`, and EVERY degree-2 offset `n : ℕ`, the kernel
    `exp (-c * (cosh (2 * u) - 1) - a * u^2)` generates strictly positive moments satisfying
    Turán's inequality `γ n * γ (n + 2) ≤ γ (n + 1)^2` and `IsHyperbolicRealPoly (jensenPoly γ 2 n)`. -/
theorem cosh_gaussian_infinite_family_all_n_turan {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (n : ℕ) :
    let Φ := coshGaussKernel c a
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  have hp := coshGaussKernel_pos_derivs_and_bounds hc ha
  let Φ := coshGaussKernel c a
  let Φ' : ℝ → ℝ := fun u => (-2 * c * Real.sinh (2 * u) - 2 * a * u) * Φ u
  let L2 : ℝ → ℝ := fun u => -4 * c * Real.cosh (2 * u) - 2 * a
  let L3 : ℝ → ℝ := fun u => -8 * c * Real.sinh (2 * u)
  have hfac_decay : ∀ r : ℝ, 0 < r → ∃ M ≥ 0, ∀ u ∈ Set.Ioi (0 : ℝ), Φ u ≤ M * Real.exp (-r * u) :=
    fun r hr => ⟨Real.exp (r ^ 2 / (4 * c)), (Real.exp_pos _).le, fun u hu => hp.2.2.2.2.2.2.2.2.2 r hr u (Set.mem_Ioi.mp hu).le⟩
  have hsingle := log_deriv3_product_closure_all_n_turan ({()} : Finset Unit) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ => Φ) (fun _ => Φ') (fun _ => L2) (fun _ => L3)
    (fun _ _ u _ => hp.1 u) (fun _ _ => hp.2.1.continuousWithinAt)
    (fun _ _ u _ => hp.2.2.2.1 u) (fun _ _ => hp.2.2.1)
    (fun _ _ => (hp.2.2.2.2.1 0).continuousAt.continuousWithinAt)
    (fun _ _ u _ => hp.2.2.2.2.1 u) (fun _ _ u _ => hp.2.2.2.2.2.1 u)
    (fun _ _ u hu => hp.2.2.2.2.2.2.1 u (Set.mem_Ioi.mp hu).le)
    (fun _ _ => ⟨1, zero_le_one, fun u _ => hp.2.2.2.2.2.2.2.1 u⟩)
    (fun _ _ => ⟨2, 2 * c + 2 * a, by linarith, fun u hu => hp.2.2.2.2.2.2.2.2.1 u (Set.mem_Ioi.mp hu).le⟩)
    ⟨(), Finset.mem_singleton_self (), one_pos, hfac_decay⟩ n
  simpa only [weightedKernelProd, Finset.prod_singleton, Real.rpow_one] using hsingle

end

#print axioms kernel_all_n_turan_of_radial_logDeriv_ineq
#print axioms kernel_all_n_turan_of_log_deriv3_nonpos
#print axioms log_deriv3_product_closure_all_n_turan
#print axioms cosh_gaussian_infinite_family_all_n_turan

end ExactFlickerTheorem.RiemannHypothesis.Research.ParametricLogConcaveTuranEngine
