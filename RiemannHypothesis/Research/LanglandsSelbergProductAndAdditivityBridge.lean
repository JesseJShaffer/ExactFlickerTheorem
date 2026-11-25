module

public import RiemannHypothesis.Research.GeneralComplexCharAbsorber
public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
public import RiemannHypothesis.Research.DirichletCharTuranEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine

@[expose] public section

/-!
# `GRH22a` — Langlands–Selberg Product Additivity (Li / Weil / Jensen) & Dedekind Quadratic-Field Bridge

Formalizes the structural Langlands–Selberg direct-sum lift for product `L`-functions:
1. **Unit-Disk Li Coefficient Additivity (`langlands_product_li_additivity_and_disk_iff`):**
   `liLogDerivCoeff (H₁ · H₂) n = liLogDerivCoeff H₁ n + liLogDerivCoeff H₂ n` for any two
   functions analytic on `Metric.ball 0 1` with `H₁ 0 ≠ 0, H₂ 0 ≠ 0`, specializing directly to
   complex self-dual pairs `χ ⊕ χ⁻¹` and Dedekind quadratic products `ξ · Λ_χ`.
2. **Guinand–Weil Prime-Power Sum Additivity (`langlands_directSum_weil_sum_additivity`):**
   `primePowerWeilSum (w₁ + w₂) g = primePowerWeilSum w₁ g + primePowerWeilSum w₂ g`, plus the
   purely real trace identity `χ n + χ⁻¹ n = 2 Re(χ n)` for every complex character `χ`.
3. **Jensen Binomial Convolution (`jensenLimitFn_binomConv_mul`):**
   `jensenLimitFn (jensenBinomConv γ₁ γ₂) w = jensenLimitFn γ₁ w * jensenLimitFn γ₂ w`.
4. **Dedekind Quadratic-Field `ζ_{ℚ(√D)}` Pólya–Jensen `RH ∧ GRH(χ)` Bridge:**
   For every `CertifiedNoSiegelZero D χ χZ` quadratic field (all 29 certified fields!), Row-0
   hyperbolicity of `dedekindQuadJensenGamma D χZ ε` unconditionally implies BOTH
   `RiemannHypothesisTarget` AND `GRH(χ)` simultaneously!
-/

-- ============================================================================
-- SECTION 1: LANGLANDS–SELBERG LI, WEIL & JENSEN BINOMIAL CONVOLUTION
-- ============================================================================

/-- Binomial convolution `(γ₁ ⋆ γ₂)_n = ∑_{k=0}^n C(n, k) γ₁(k) γ₂(n - k)` of Jensen sequences. -/
noncomputable def jensenBinomConv (γ₁ γ₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * γ₁ k * γ₂ (n - k)

private theorem analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ n : ℕ, AnalyticOnNhd ℂ (iteratedDeriv n f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | n + 1 => by
    rw [iteratedDeriv_succ]
    exact (analyticOnNhd_iteratedDeriv hf n).deriv

private theorem iteratedDeriv_add_of_analyticOnNhd {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ (n : ℕ) (z : ℂ), z ∈ U → iteratedDeriv n (fun w => f w + g w) z =
      iteratedDeriv n f z + iteratedDeriv n g z
  | 0, z, _ => by simp [iteratedDeriv_zero]
  | n + 1, z, hz => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun w => f w + g w) =ᶠ[𝓝 z]
        fun w => iteratedDeriv n f w + iteratedDeriv n g w := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact iteratedDeriv_add_of_analyticOnNhd hU hf hg n w hw
    rw [heq.deriv_eq]
    exact deriv_add (analyticOnNhd_iteratedDeriv hf n z hz).differentiableAt
      (analyticOnNhd_iteratedDeriv hg n z hz).differentiableAt

private theorem iteratedDeriv_congr_nhds {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    ∀ n : ℕ, iteratedDeriv n f z = iteratedDeriv n g z
  | 0 => by simpa [iteratedDeriv_zero] using h.self_of_nhds
  | n + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hprev : iteratedDeriv n f =ᶠ[𝓝 z] iteratedDeriv n g := by
      filter_upwards [h.eventually_nhds] with w hw
      exact iteratedDeriv_congr_nhds hw n
    exact hprev.deriv_eq

private theorem isOpen_of_eq {α : Type*} [TopologicalSpace α] {s t : Set α}
    (hs : IsOpen s) (heq : s = t) : IsOpen t := heq ▸ hs

/-- **`GRH22a.1a` (Langlands–Selberg Unit-Disk Li Coefficient Additivity & Specializations):** -/
theorem langlands_product_li_additivity_and_disk_iff :
    (∀ {H₁ H₂ : ℂ → ℂ}, AnalyticOnNhd ℂ H₁ (Metric.ball 0 1) → AnalyticOnNhd ℂ H₂ (Metric.ball 0 1) →
      H₁ 0 ≠ 0 → H₂ 0 ≠ 0 →
      AnalyticOnNhd ℂ (fun u => H₁ u * H₂ u) (Metric.ball 0 1) ∧
      (H₁ 0 * H₂ 0 ≠ 0) ∧
      ((∀ u : ℂ, ‖u‖ < 1 → H₁ u * H₂ u ≠ 0) ↔
        (∀ u : ℂ, ‖u‖ < 1 → H₁ u ≠ 0) ∧ (∀ u : ℂ, ‖u‖ < 1 → H₂ u ≠ 0)) ∧
      (∀ n : ℕ, liLogDerivCoeff (fun u => H₁ u * H₂ u) n =
        liLogDerivCoeff H₁ n + liLogDerivCoeff H₂ n)) ∧
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (∀ n : ℕ, liLogDerivCoeff (fun u => generalCharUnitDiskH q χ u * generalCharUnitDiskH q χ⁻¹ u) n =
        liLogDerivCoeff (generalCharUnitDiskH q χ) n + liLogDerivCoeff (generalCharUnitDiskH q χ⁻¹) n) ∧
      (∀ n : ℕ, liLogDerivCoeff (fun u => xiUnitDiskH u * generalCharUnitDiskH q χ u) n =
        liLogDerivCoeff xiUnitDiskH n + liLogDerivCoeff (generalCharUnitDiskH q χ) n)) := by
  have hmain : ∀ {H₁ H₂ : ℂ → ℂ}, AnalyticOnNhd ℂ H₁ (Metric.ball 0 1) →
      AnalyticOnNhd ℂ H₂ (Metric.ball 0 1) → H₁ 0 ≠ 0 → H₂ 0 ≠ 0 →
      AnalyticOnNhd ℂ (fun u => H₁ u * H₂ u) (Metric.ball 0 1) ∧
      (H₁ 0 * H₂ 0 ≠ 0) ∧
      ((∀ u : ℂ, ‖u‖ < 1 → H₁ u * H₂ u ≠ 0) ↔
        (∀ u : ℂ, ‖u‖ < 1 → H₁ u ≠ 0) ∧ (∀ u : ℂ, ‖u‖ < 1 → H₂ u ≠ 0)) ∧
      (∀ n : ℕ, liLogDerivCoeff (fun u => H₁ u * H₂ u) n =
        liLogDerivCoeff H₁ n + liLogDerivCoeff H₂ n) := by
    intro H₁ H₂ h1 h2 h10 h20
    have hprod_an : AnalyticOnNhd ℂ (fun u => H₁ u * H₂ u) (Metric.ball 0 1) := h1.mul h2
    have h0_ne : H₁ 0 * H₂ 0 ≠ 0 := mul_ne_zero h10 h20
    have hdisk_iff : (∀ u : ℂ, ‖u‖ < 1 → H₁ u * H₂ u ≠ 0) ↔
        (∀ u : ℂ, ‖u‖ < 1 → H₁ u ≠ 0) ∧ (∀ u : ℂ, ‖u‖ < 1 → H₂ u ≠ 0) := by
      constructor
      · intro h; exact ⟨fun u hu => (mul_ne_zero_iff.mp (h u hu)).1,
          fun u hu => (mul_ne_zero_iff.mp (h u hu)).2⟩
      · rintro ⟨ha, hb⟩ u hu; exact mul_ne_zero (ha u hu) (hb u hu)
    let U : Set ℂ := Metric.ball 0 1 ∩ {u : ℂ | H₁ u ≠ 0} ∩ {u : ℂ | H₂ u ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_of_eq ((Metric.isOpen_ball.inter
        (h1.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne)).inter
        (h2.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne)) (by
          ext u; simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto)
    have h0U : (0 : ℂ) ∈ U := ⟨⟨Metric.mem_ball_self zero_lt_one, h10⟩, h20⟩
    have hU_sub : U ⊆ Metric.ball 0 1 := fun _ hu => hu.1.1
    have hf1_an : AnalyticOnNhd ℂ (fun u => deriv H₁ u / H₁ u) U :=
      ((h1.deriv.mono hU_sub).div (h1.mono hU_sub) fun _ hu => hu.1.2)
    have hf2_an : AnalyticOnNhd ℂ (fun u => deriv H₂ u / H₂ u) U :=
      ((h2.deriv.mono hU_sub).div (h2.mono hU_sub) fun _ hu => hu.2)
    have heq_nhds : (fun u => deriv (fun z => H₁ z * H₂ z) u / (H₁ u * H₂ u)) =ᶠ[𝓝 (0 : ℂ)]
        fun u => deriv H₁ u / H₁ u + deriv H₂ u / H₂ u := by
      filter_upwards [hU_open.mem_nhds h0U] with u hu
      have hd1 : DifferentiableAt ℂ H₁ u := (h1 u hu.1.1).differentiableAt
      have hd2 : DifferentiableAt ℂ H₂ u := (h2 u hu.1.1).differentiableAt
      rw [deriv_fun_mul hd1 hd2, add_div, mul_div_mul_right _ _ hu.2, mul_div_mul_left _ _ hu.1.2]
    refine ⟨hprod_an, h0_ne, hdisk_iff, fun n => ?_⟩
    unfold liLogDerivCoeff
    rw [iteratedDeriv_congr_nhds heq_nhds n,
      iteratedDeriv_add_of_analyticOnNhd hU_open hf1_an hf2_an n 0 h0U, mul_add]
  refine ⟨hmain, fun q _ hq2 χ hprim => ?_⟩
  have hχ := generalCharAbsorber_differentiable_and_unitDisk_analytic hq2 hprim
  have hχi := generalCharAbsorber_differentiable_and_unitDisk_analytic hq2 hprim.inv
  have hξ := xiUnitDiskH_analyticOn_unitDisk
  exact ⟨(hmain hχ.2.1 hχi.2.1 hχ.2.2 hχi.2.2).2.2.2,
    (hmain hξ.2.1 hχ.2.1 hξ.2.2.2 hχ.2.2).2.2.2⟩

/-- Conjugation law for ANY complex Dirichlet character `χ : DirichletCharacter ℂ q`. -/
theorem char_inv_eq_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ⁻¹ (n : ZMod q) = starRingEnd ℂ (χ (n : ZMod q)) := by
  by_cases hu : IsUnit (n : ZMod q)
  · have hmul : χ⁻¹ (n : ZMod q) * χ (n : ZMod q) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    have hne : χ (n : ZMod q) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    have h1 : ‖χ (n : ZMod q)‖ = 1 := by
      have hnm : ‖χ⁻¹ (n : ZMod q)‖ * ‖χ (n : ZMod q)‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      nlinarith [χ.norm_le_one (n : ZMod q), χ⁻¹.norm_le_one (n : ZMod q),
        norm_nonneg (χ (n : ZMod q)), norm_nonneg (χ⁻¹ (n : ZMod q))]
    have hns : starRingEnd ℂ (χ (n : ZMod q)) * χ (n : ZMod q) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]; norm_num
    exact mul_right_cancel₀ hne (hmul.trans hns.symm)
  · rw [χ.map_nonunit hu, χ⁻¹.map_nonunit hu, map_zero]

/-- **`GRH22a.1b` (Langlands–Selberg Guinand–Weil Prime-Power Sum Additivity & Real Trace):** -/
theorem langlands_directSum_weil_sum_additivity
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    (w₁ w₂ : ℕ → ℂ) (hw₁ : ∀ n : ℕ, ‖w₁ n‖ ≤ 1) (hw₂ : ∀ n : ℕ, ‖w₂ n‖ ≤ 1) :
    let g := shiftedGaussianConv S α t₀ x c
    (∀ n : ℕ, primePowerWeilTerm (fun k => w₁ k + w₂ k) g n =
      primePowerWeilTerm w₁ g n + primePowerWeilTerm w₂ g n) ∧
    primePowerWeilSum (fun k => w₁ k + w₂ k) g = primePowerWeilSum w₁ g + primePowerWeilSum w₂ g ∧
    (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ),
      χ (n : ZMod q) + χ⁻¹ (n : ZMod q) = ((2 * (χ (n : ZMod q)).re : ℝ) : ℂ)) := by
  intro g
  have hterm : ∀ n : ℕ, primePowerWeilTerm (fun k => w₁ k + w₂ k) g n =
      primePowerWeilTerm w₁ g n + primePowerWeilTerm w₂ g n := fun n => by
    unfold primePowerWeilTerm
    split_ifs with h
    · rw [map_add]; ring
    · simp
  have hs1 : Summable (primePowerWeilTerm w₁ g) :=
    Summable.of_norm (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c w₁ hw₁).2.1
  have hs2 : Summable (primePowerWeilTerm w₂ g) :=
    Summable.of_norm (primePowerWeilSum_summable_and_6fact_bisection S hα t₀ x c w₂ hw₂).2.1
  have hsum : primePowerWeilSum (fun k => w₁ k + w₂ k) g =
      primePowerWeilSum w₁ g + primePowerWeilSum w₂ g := by
    unfold primePowerWeilSum
    simp_rw [hterm]
    exact hs1.tsum_add hs2
  refine ⟨hterm, hsum, fun q χ n => ?_⟩
  rw [char_inv_eq_conj χ n, Complex.add_conj]

private theorem sum_range_cauchy_eq_filter {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), f k (n - k) =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N), f p.1 p.2 := by
  have h1 : ∀ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), f k (n - k) =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 = n), f p.1 p.2 := fun n hn => by
    have hnlt : n < N := Finset.mem_range.mp hn
    refine Finset.sum_bij (fun k _ => (k, n - k)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by lia),
        Finset.mem_range.mpr (by lia)⟩, by lia⟩
    · intro k₁ _ k₂ _ hpair; exact congrArg Prod.fst hpair
    · intro p hp
      obtain ⟨_, hsum⟩ := Finset.mem_filter.mp hp
      exact ⟨p.1, Finset.mem_range.mpr (by lia), Prod.ext rfl (by dsimp only; lia)⟩
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_product]
    constructor
    · rintro ⟨n, hn, ⟨hp, hsum⟩⟩; exact ⟨hp, by lia⟩
    · rintro ⟨hp, hlt⟩; exact ⟨p.1 + p.2, hlt, hp, rfl⟩
  · intro n₁ _ n₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
    exact (Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2

private theorem cauchy_product_summable_and_tsum {α : Type*} [NormedCommRing α] [CompleteSpace α]
    {a b : ℕ → α} (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖)) :
    Summable (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖) ∧
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) = (∑' k : ℕ, a k) * (∑' m : ℕ, b m) := by
  have hsum_nn : Summable (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), ‖a k‖ * ‖b (n - k)‖) := by
    refine summable_of_sum_range_le (c := (∑' k : ℕ, ‖a k‖) * (∑' m : ℕ, ‖b m‖))
      (fun _ => Finset.sum_nonneg fun _ _ => by positivity) fun N => ?_
    rw [sum_range_cauchy_eq_filter (fun i j => ‖a i‖ * ‖b j‖)]
    have hsub : (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N) ⊆
        Finset.range N ×ˢ Finset.range N := Finset.filter_subset _ _
    calc ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N), ‖a p.1‖ * ‖b p.2‖
        ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖a p.1‖ * ‖b p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ k ∈ Finset.range N, ‖a k‖) * (∑ m ∈ Finset.range N, ‖b m‖) := by
          rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by simp only [Finset.mul_sum]
      _ ≤ (∑' k : ℕ, ‖a k‖) * (∑' m : ℕ, ‖b m‖) :=
          mul_le_mul (ha.sum_le_tsum _ fun _ _ => norm_nonneg _) (hb.sum_le_tsum _ fun _ _ => norm_nonneg _)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  have hc_norm : Summable (fun n : ℕ => ‖∑ k ∈ Finset.range (n + 1), a k * b (n - k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_mul_le _ _)) hsum_nn
  refine ⟨hsum_nn, ?_⟩
  have hlim_prod : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, a k) * (∑ m ∈ Finset.range N, b m))
      atTop (𝓝 ((∑' k : ℕ, a k) * (∑' m : ℕ, b m))) :=
    ((Summable.of_norm ha).hasSum.tendsto_sum_nat).mul ((Summable.of_norm hb).hasSum.tendsto_sum_nat)
  have hlim_diff : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range N, a k) * (∑ m ∈ Finset.range N, b m) -
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) atTop (𝓝 0) := by
    have hA_tail : Tendsto (fun N : ℕ => (∑' k : ℕ, ‖a k‖) - ∑ k ∈ Finset.range (N / 2), ‖a k‖) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun m => ⟨2 * m, fun n hn => by lia⟩
      simpa using ((tendsto_const_nhds (x := ∑' k : ℕ, ‖a k‖)).sub (ha.hasSum.tendsto_sum_nat.comp hdiv))
    have hB_tail : Tendsto (fun N : ℕ => (∑' m : ℕ, ‖b m‖) - ∑ m ∈ Finset.range (N / 2), ‖b m‖) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun m => ⟨2 * m, fun n hn => by lia⟩
      simpa using ((tendsto_const_nhds (x := ∑' m : ℕ, ‖b m‖)).sub (hb.hasSum.tendsto_sum_nat.comp hdiv))
    have hzero : Tendsto (fun N : ℕ =>
        ((∑' k : ℕ, ‖a k‖) - ∑ k ∈ Finset.range (N / 2), ‖a k‖) * (∑' m : ℕ, ‖b m‖) +
        (∑' k : ℕ, ‖a k‖) * ((∑' m : ℕ, ‖b m‖) - ∑ m ∈ Finset.range (N / 2), ‖b m‖)) atTop (𝓝 0) := by
      simpa using (hA_tail.mul_const _).add (hB_tail.const_mul _)
    refine squeeze_zero_norm (fun N => ?_) hzero
    have hprod_eq : (∑ k ∈ Finset.range N, a k) * (∑ m ∈ Finset.range N, b m) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, a p.1 * b p.2 := by
      rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [hprod_eq, sum_range_cauchy_eq_filter (fun i j => a i * b j)]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
      (fun p => p.1 + p.2 < N) (fun p => a p.1 * b p.2)
    have hsub_eq : (∑ p ∈ Finset.range N ×ˢ Finset.range N, a p.1 * b p.2) -
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N), a p.1 * b p.2 =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)), a p.1 * b p.2 :=
      sub_eq_of_eq_add' hpart.symm
    rw [hsub_eq]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => norm_mul_le _ _).trans ?_)
    let R1 : Finset (ℕ × ℕ) := (Finset.range N \ Finset.range (N / 2)) ×ˢ Finset.range N
    let R2 : Finset (ℕ × ℕ) := Finset.range N ×ˢ (Finset.range N \ Finset.range (N / 2))
    have hcov : (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)) ⊆ R1 ∪ R2 := fun p hp => by
      obtain ⟨hprod, hge⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      rw [Finset.mem_union]
      by_cases h1h : N / 2 ≤ p.1
      · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨h1, by simp [Finset.mem_range]; lia⟩, h2⟩)
      · exact Or.inr (Finset.mem_product.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨h2, by simp [Finset.mem_range]; lia⟩⟩)
    have hle_un : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)), ‖a p.1‖ * ‖b p.2‖ ≤
        (∑ p ∈ R1, ‖a p.1‖ * ‖b p.2‖) + ∑ p ∈ R2, ‖a p.1‖ * ‖b p.2‖ := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ × ℕ => ‖a p.1‖ * ‖b p.2‖) hcov fun _ _ _ => by positivity
      have h2 := Finset.sum_union_inter (s₁ := R1) (s₂ := R2) (f := fun p : ℕ × ℕ => ‖a p.1‖ * ‖b p.2‖)
      have h3 : 0 ≤ ∑ p ∈ R1 ∩ R2, ‖a p.1‖ * ‖b p.2‖ := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hR1 : ∑ p ∈ R1, ‖a p.1‖ * ‖b p.2‖ ≤
        ((∑' k : ℕ, ‖a k‖) - ∑ k ∈ Finset.range (N / 2), ‖a k‖) * (∑' m : ℕ, ‖b m‖) := by
      dsimp only [R1]; rw [Finset.sum_product]
      have h1 : ∑ k ∈ Finset.range N \ Finset.range (N / 2), ∑ m ∈ Finset.range N, ‖a k‖ * ‖b m‖ =
          (∑ k ∈ Finset.range N \ Finset.range (N / 2), ‖a k‖) * (∑ m ∈ Finset.range N, ‖b m‖) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      have hsdiff : (∑ k ∈ Finset.range N \ Finset.range (N / 2), ‖a k‖) + (∑ k ∈ Finset.range (N / 2), ‖a k‖) =
          ∑ k ∈ Finset.range N, ‖a k‖ := Finset.sum_sdiff (Finset.range_mono (Nat.div_le_self N 2))
      have ha_le : ∑ k ∈ Finset.range N \ Finset.range (N / 2), ‖a k‖ ≤
          (∑' k : ℕ, ‖a k‖) - ∑ k ∈ Finset.range (N / 2), ‖a k‖ := by
        linarith [ha.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _]
      exact mul_le_mul ha_le (hb.sum_le_tsum _ fun _ _ => norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by linarith [ha.sum_le_tsum (Finset.range (N / 2)) fun _ _ => norm_nonneg _])
    have hR2 : ∑ p ∈ R2, ‖a p.1‖ * ‖b p.2‖ ≤
        (∑' k : ℕ, ‖a k‖) * ((∑' m : ℕ, ‖b m‖) - ∑ m ∈ Finset.range (N / 2), ‖b m‖) := by
      dsimp only [R2]; rw [Finset.sum_product]
      have h1 : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N \ Finset.range (N / 2), ‖a k‖ * ‖b m‖ =
          (∑ k ∈ Finset.range N, ‖a k‖) * (∑ m ∈ Finset.range N \ Finset.range (N / 2), ‖b m‖) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      have hsdiff : (∑ m ∈ Finset.range N \ Finset.range (N / 2), ‖b m‖) + (∑ m ∈ Finset.range (N / 2), ‖b m‖) =
          ∑ m ∈ Finset.range N, ‖b m‖ := Finset.sum_sdiff (Finset.range_mono (Nat.div_le_self N 2))
      have hb_le : ∑ m ∈ Finset.range N \ Finset.range (N / 2), ‖b m‖ ≤
          (∑' m : ℕ, ‖b m‖) - ∑ m ∈ Finset.range (N / 2), ‖b m‖ := by
        linarith [hb.sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _]
      exact mul_le_mul (ha.sum_le_tsum _ fun _ _ => norm_nonneg _) hb_le
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
    linarith
  have hlim_c : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), a k * b (n - k))
      atTop (𝓝 ((∑' k : ℕ, a k) * (∑' m : ℕ, b m))) := by
    have hsub := hlim_prod.sub hlim_diff
    simpa only [sub_zero, sub_sub_cancel] using hsub
  exact tendsto_nhds_unique (Summable.of_norm hc_norm).hasSum.tendsto_sum_nat hlim_c

/-- **`GRH22a.1c` (Jensen Binomial Convolution Exponential Generating Product):** -/
theorem jensenLimitFn_binomConv_mul {γ₁ γ₂ : ℕ → ℝ}
    (h1 : ∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |γ₁ k| * R ^ k / (Nat.factorial k : ℝ)))
    (h2 : ∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |γ₂ k| * R ^ k / (Nat.factorial k : ℝ))) :
    (∀ R : ℝ, 0 < R →
      Summable (fun n : ℕ => |jensenBinomConv γ₁ γ₂ n| * R ^ n / (Nat.factorial n : ℝ))) ∧
    (∀ w : ℂ, jensenLimitFn (jensenBinomConv γ₁ γ₂) w = jensenLimitFn γ₁ w * jensenLimitFn γ₂ w) := by
  have hch_fac : ∀ n k : ℕ, k ≤ n →
      (Nat.choose n k : ℝ) / (Nat.factorial n : ℝ) =
        1 / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := fun n k hkn => by
    have hnat : Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k)) = Nat.factorial n := by
      have := Nat.choose_mul_factorial_mul_factorial hkn; linarith
    have hR : (Nat.choose n k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) =
        (Nat.factorial n : ℝ) := by exact_mod_cast hnat
    have hn0 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : (Nat.factorial (n - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [div_eq_div_iff hn0 (mul_ne_zero hk0 hnk0), one_mul]; exact hR
  have hsum_R : ∀ R : ℝ, 0 < R →
      Summable (fun n : ℕ => |jensenBinomConv γ₁ γ₂ n| * R ^ n / (Nat.factorial n : ℝ)) := by
    intro R hR
    let a : ℕ → ℝ := fun k => |γ₁ k| * R ^ k / (Nat.factorial k : ℝ)
    let b : ℕ → ℝ := fun k => |γ₂ k| * R ^ k / (Nat.factorial k : ℝ)
    have ha : Summable (fun k => ‖a k‖) :=
      (h1 R hR).congr fun k => (Real.norm_of_nonneg (show 0 ≤ a k by dsimp only [a]; positivity)).symm
    have hb : Summable (fun k => ‖b k‖) :=
      (h2 R hR).congr fun k => (Real.norm_of_nonneg (show 0 ≤ b k by dsimp only [b]; positivity)).symm
    have hcauchy := (cauchy_product_summable_and_tsum ha hb).1.congr fun n =>
      Finset.sum_congr rfl fun k _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [a]; positivity),
          Real.norm_eq_abs, abs_of_nonneg (by dsimp only [b]; positivity)]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hcauchy
    unfold jensenBinomConv
    calc |∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * γ₁ k * γ₂ (n - k)| * R ^ n / (Nat.factorial n : ℝ)
        ≤ (∑ k ∈ Finset.range (n + 1), |(Nat.choose n k : ℝ) * γ₁ k * γ₂ (n - k)|) * R ^ n / (Nat.factorial n : ℝ) := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (n + 1), |(Nat.choose n k : ℝ) * γ₁ k * γ₂ (n - k)| * R ^ n / (Nat.factorial n : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_div]
      _ = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow : R ^ n = R ^ k * R ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hpow]
          dsimp only [a, b]
          have hc := hch_fac n k hkn
          calc (Nat.choose n k : ℝ) * |γ₁ k| * |γ₂ (n - k)| * (R ^ k * R ^ (n - k)) / (Nat.factorial n : ℝ)
              = ((Nat.choose n k : ℝ) / (Nat.factorial n : ℝ)) * (|γ₁ k| * R ^ k * (|γ₂ (n - k)| * R ^ (n - k))) := by ring
            _ = (1 / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ))) *
                  (|γ₁ k| * R ^ k * (|γ₂ (n - k)| * R ^ (n - k))) := by rw [hc]
            _ = |γ₁ k| * R ^ k / (Nat.factorial k : ℝ) * (|γ₂ (n - k)| * R ^ (n - k) / (Nat.factorial (n - k) : ℝ)) := by ring
  refine ⟨hsum_R, fun w => ?_⟩
  let A : ℕ → ℂ := fun k => ((γ₁ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * w ^ k
  let B : ℕ → ℂ := fun k => ((γ₂ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * w ^ k
  have hRpos : 0 < ‖w‖ + 1 := by positivity
  have hA_norm : Summable (fun k => ‖A k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      dsimp only [A]; rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow,
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (by linarith) k) (abs_nonneg _)) (Nat.cast_nonneg _))
      (h1 (‖w‖ + 1) hRpos)
  have hB_norm : Summable (fun k => ‖B k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      dsimp only [B]; rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow,
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (by linarith) k) (abs_nonneg _)) (Nat.cast_nonneg _))
      (h2 (‖w‖ + 1) hRpos)
  have hprod := (cauchy_product_summable_and_tsum hA_norm hB_norm).2
  unfold jensenLimitFn
  rw [← hprod]
  refine tsum_congr fun n => ?_
  unfold jensenBinomConv
  rw [Complex.ofReal_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : w ^ n = w ^ k * w ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hcC : ((Nat.choose n k : ℝ) : ℂ) / ((Nat.factorial n : ℕ) : ℂ) =
      1 / (((Nat.factorial k : ℕ) : ℂ) * ((Nat.factorial (n - k) : ℕ) : ℂ)) := by
    have := congrArg Complex.ofReal (hch_fac n k hkn)
    simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using this
  dsimp only [A, B]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, hpow]
  calc ((Nat.choose n k : ℝ) : ℂ) * (γ₁ k : ℂ) * (γ₂ (n - k) : ℂ) / ((Nat.factorial n : ℕ) : ℂ) *
          (w ^ k * w ^ (n - k))
      = (((Nat.choose n k : ℝ) : ℂ) / ((Nat.factorial n : ℕ) : ℂ)) *
          ((γ₁ k : ℂ) * w ^ k * ((γ₂ (n - k) : ℂ) * w ^ (n - k))) := by ring
    _ = (1 / (((Nat.factorial k : ℕ) : ℂ) * ((Nat.factorial (n - k) : ℕ) : ℂ))) *
          ((γ₁ k : ℂ) * w ^ k * ((γ₂ (n - k) : ℂ) * w ^ (n - k))) := by rw [hcC]
    _ = (γ₁ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ) * w ^ k *
          ((γ₂ (n - k) : ℂ) / ((Nat.factorial (n - k) : ℕ) : ℂ) * w ^ (n - k)) := by ring

-- ============================================================================
-- SECTION 2: DEDEKIND QUADRATIC-FIELD `ζ_{ℚ(√D)}` PÓLYA–JENSEN `RH ∧ GRH` BRIDGE
-- ============================================================================

/-- Dedekind quadratic-field self-dual convolution kernel
    `Φ_{ℚ(√D)}(u) = (1 / 2) ∫_ℝ Φ_*(v) Φ_{D, χZ, ε}(u - v) dv`. -/
noncomputable def dedekindQuadKernel (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ v : ℝ, polyaKernelPhi v * charPolyaKernel D χZ ε (u - v)

/-- Dedekind quadratic-field Jensen sequence `γ_n(ζ_{ℚ(√D)}) = (γ(ξ) ⋆ γ(χ_D))_n`. -/
noncomputable def dedekindQuadJensenGamma (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (n : ℕ) : ℝ :=
  jensenBinomConv xiPolyaJensenGamma (charPolyaJensenGamma D χZ ε) n

/-- **`GRH22a.2` (Dedekind Quadratic-Field `ζ_{ℚ(√D)}` Product Series & Pólya–Jensen `RH ∧ GRH(χ)` Bridge):**
    For EVERY unconditionally Siegel-zero-free quadratic field (`CertifiedNoSiegelZero D χ χZ`):
    1. `completedXiAbsorber (1/4 - z^2) * completedCharAbsorber D χZ ε (1/4 - z^2) = jensenLimitFn (dedekindQuadJensenGamma D χZ ε) (z^2)`;
    2. `∀ R > 0, Summable (fun n => |dedekindQuadJensenGamma D χZ ε n| * R^n / n!)`;
    3. Row-0 hyperbolicity unconditionally implies BOTH `RiemannHypothesisTarget` AND `GRH(χ)`! -/
theorem dedekindQuad_polya_bridge_and_jensen_rh_grh {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hcert : CertifiedNoSiegelZero D χ χZ) :
    let ε : CharParity := if χ.Even then .even0 else .odd1
    (∀ z : ℂ, completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) * completedCharAbsorber D χZ ε ((1 / 4 : ℂ) - z ^ 2) =
      jensenLimitFn (dedekindQuadJensenGamma D χZ ε) (z ^ 2)) ∧
    (∀ R : ℝ, 0 < R →
      Summable (fun n : ℕ => |dedekindQuadJensenGamma D χZ ε n| * R ^ n / (Nat.factorial n : ℝ))) ∧
    ((∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma D χZ ε) d 0)) →
      RiemannHypothesisTarget ∧
      (∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2)) := by
  intro ε
  obtain ⟨hprim, hinv, hroot, hlift, _, hnosiegel, _⟩ := hcert
  have hxi_ser : ∀ z : ℂ, completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) = jensenLimitFn xiPolyaJensenGamma (z ^ 2) := fun z => by
    unfold jensenLimitFn
    have hhs := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series z).2
    rw [← hhs.tsum_eq]
    exact tsum_congr fun n => by rw [pow_mul]
  have hxi_sum : ∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |xiPolyaJensenGamma k| * R ^ k / (Nat.factorial k : ℝ)) := fun R hR => by
    have hhs := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series ((Real.sqrt R : ℝ) : ℂ)).2.summable
    have hreal : Summable (fun k : ℕ => xiPolyaJensenGamma k / (Nat.factorial k : ℝ) * R ^ k) := by
      have hre := hhs.map (Complex.reCLM : ℂ →L[ℝ] ℝ) Complex.reCLM.continuous
      refine hre.congr fun k => ?_
      have hsq : ((Real.sqrt R : ℝ) : ℂ) ^ (2 * k) = ((R ^ k : ℝ) : ℂ) := by
        rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hR.le, Complex.ofReal_pow]
      simp only [Function.comp_apply, Complex.reCLM_apply, hsq, ← Complex.ofReal_natCast,
        ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine hreal.congr fun k => ?_
    rw [abs_of_pos (xiPolyaJensenGamma_pos_and_raw_moments_logConvex k).2.1]; ring
  have hch_br := completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD2 hlift ε rfl
  have hconv := jensenLimitFn_binomConv_mul hxi_sum hch_br.2.2
  have hprod_eq : ∀ z : ℂ, completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) *
      completedCharAbsorber D χZ ε ((1 / 4 : ℂ) - z ^ 2) =
      jensenLimitFn (dedekindQuadJensenGamma D χZ ε) (z ^ 2) := fun z => by
    unfold dedekindQuadJensenGamma
    rw [hconv.2 (z ^ 2), ← hxi_ser z, ← hch_br.2.1 z]
  refine ⟨hprod_eq, hconv.1, fun hhyp => ?_⟩
  have hG_ne0 : ∃ w : ℂ, jensenLimitFn (dedekindQuadJensenGamma D χZ ε) w ≠ 0 := by
    refine ⟨(1 / 4 : ℂ), ?_⟩
    rw [show (1 / 4 : ℂ) = (1 / 2 : ℂ) ^ 2 by norm_num, ← hprod_eq (1 / 2 : ℂ),
      show (1 / 4 : ℂ) - (1 / 2 : ℂ) ^ 2 = (1 : ℂ) * (1 - 1) by norm_num]
    have hxi1 : completedXiAbsorber ((1 : ℂ) * (1 - 1)) ≠ 0 := by
      have h0 := xiUnitDiskH_origin_and_circle_ray.1
      unfold xiUnitDiskH at h0
      rw [show -(0 : ℂ) / (1 - 0) ^ 2 = 0 by norm_num] at h0
      rw [show (1 : ℂ) * (1 - 1) = 0 by ring, h0]; norm_num
    have hD_c0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hχ_ne1 : χ ≠ 1 := fun h => by rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hprim; lia
    have hL1 : DirichletCharacter.LFunction χ 1 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) (by norm_num)
    have hcomp1 : DirichletCharacter.completedLFunction χ 1 ≠ 0 := fun hc0 =>
      hL1 (by rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inl one_ne_zero), hc0, zero_div])
    have hch1 : completedCharAbsorber D χZ ε ((1 : ℂ) * (1 - 1)) ≠ 0 := by
      rcases χ.even_or_odd with he | ho
      · simp only [ε, he, ↓reduceIte]
        rw [completedCharAbsorber_even_eq_completedLFunction hD2 hprim he hinv hroot hlift.1 1]
        exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hD_c0) hcomp1
      · simp only [ε, ho.not_even, ↓reduceIte]
        rw [completedCharAbsorber_odd_eq_completedLFunction hD2 hprim ho hinv hroot hlift.1 1]
        exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hD_c0) hcomp1
    exact mul_ne_zero hxi1 hch1
  constructor
  · intro s hz h0 h1
    let z : ℂ := s - (1 / 2 : ℂ)
    have hne0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
    have hxi0 : completedXiAbsorber (s * (1 - s)) = 0 := by
      rw [completedXiAbsorber_eq_completedRiemannZeta hne0 hne1,
        show completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s by
          rw [riemannZeta_def_of_ne_zero hne0, div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos h0)],
        hz, zero_mul, mul_zero]
    have hG0 : jensenLimitFn (dedekindQuadJensenGamma D χZ ε) (z ^ 2) = 0 := by
      rw [← hprod_eq z, show (1 / 4 : ℂ) - z ^ 2 = s * (1 - s) by dsimp only [z]; ring, hxi0, zero_mul]
    have him0 : (z ^ 2).im = 0 :=
      (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hconv.1).2.2 hG_ne0 hhyp (z ^ 2) hG0
    have him_prod : 2 * z.re * z.im = 0 := by rw [sq, Complex.mul_im] at him0; linarith
    rcases mul_eq_zero.mp him_prod with h2re | hzim
    · dsimp only [z] at h2re; simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at h2re; linarith
    · have hsim : s.im = 0 := by
        dsimp only [z] at hzim; simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im] at hzim; linarith
      have hs_real : s = (s.re : ℂ) := by apply Complex.ext <;> simp [hsim]
      rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
      · have h1s_z : riemannZeta ((1 - s.re : ℝ) : ℂ) = 0 := by
          have h1s_ne0 : ((1 - s.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          have h1s_ne1 : ((1 - s.re : ℝ) : ℂ) ≠ 1 := by
            intro heq1; have := congrArg Complex.re heq1; simp at this; linarith
          have hsym : ((1 - s.re : ℝ) : ℂ) * (1 - ((1 - s.re : ℝ) : ℂ)) = (s.re : ℂ) * (1 - (s.re : ℂ)) := by push_cast; ring
          rw [hs_real] at hxi0
          have h0' : completedXiAbsorber (((1 - s.re : ℝ) : ℂ) * (1 - ((1 - s.re : ℝ) : ℂ))) = 0 := by rwa [hsym]
          rw [completedXiAbsorber_eq_completedRiemannZeta h1s_ne0 h1s_ne1] at h0'
          have hfac : (1 / 2 : ℂ) * ((1 - s.re : ℝ) : ℂ) * (((1 - s.re : ℝ) : ℂ) - 1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) h1s_ne0) (sub_ne_zero.mpr h1s_ne1)
          have hcomp0 : completedRiemannZeta ((1 - s.re : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h0').resolve_left hfac
          rw [riemannZeta_def_of_ne_zero h1s_ne0, hcomp0, zero_div]
        exact False.elim (completedXiAbsorber_nonzero_on_real_critical_interval (by linarith) (by linarith) h1s_z)
      · exact heq
      · rw [hs_real] at hz
        exact False.elim (completedXiAbsorber_nonzero_on_real_critical_interval hgt h1 hz)
  · intro s hz h0 h1
    let z : ℂ := s - (1 / 2 : ℂ)
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    have hcomp0 : DirichletCharacter.completedLFunction χ s = 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)] at hz
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def] at hz
        exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
      · rw [ho.gammaFactor_def] at hz
        exact (div_eq_zero_iff.mp hz).resolve_right
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith))
    have hG0 : jensenLimitFn (dedekindQuadJensenGamma D χZ ε) (z ^ 2) = 0 := by
      rw [← hprod_eq z, show (1 / 4 : ℂ) - z ^ 2 = s * (1 - s) by dsimp only [z]; ring]
      rcases χ.even_or_odd with he | ho
      · simp only [ε, he, ↓reduceIte]
        rw [completedCharAbsorber_even_eq_completedLFunction hD2 hprim he hinv hroot hlift.1 s, hcomp0, mul_zero, mul_zero]
      · simp only [ε, ho.not_even, ↓reduceIte]
        rw [completedCharAbsorber_odd_eq_completedLFunction hD2 hprim ho hinv hroot hlift.1 s, hcomp0, mul_zero, mul_zero]
    have him0 : (z ^ 2).im = 0 :=
      (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hconv.1).2.2 hG_ne0 hhyp (z ^ 2) hG0
    have him_prod : 2 * z.re * z.im = 0 := by rw [sq, Complex.mul_im] at him0; linarith
    rcases mul_eq_zero.mp him_prod with h2re | hzim
    · dsimp only [z] at h2re; simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at h2re; linarith
    · have hsim : s.im = 0 := by
        dsimp only [z] at hzim; simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im] at hzim; linarith
      have hs_real : s = (s.re : ℂ) := by apply Complex.ext <;> simp [hsim]
      rcases lt_trichotomy s.re (1 / 2 : ℝ) with hlt | heq | hgt
      · have h1s := (primitive_dirichlet_LFunction_zero_symm_one_sub hprim h0 h1).mp hz
        rw [hinv, hs_real, show (1 : ℂ) - (s.re : ℂ) = ((1 - s.re : ℝ) : ℂ) by push_cast; rfl] at h1s
        exact False.elim (hnosiegel (1 - s.re) (by linarith) (by linarith) h1s)
      · exact heq
      · rw [hs_real] at hz; exact False.elim (hnosiegel s.re hgt h1 hz)

end

#print axioms langlands_product_li_additivity_and_disk_iff
#print axioms char_inv_eq_conj
#print axioms langlands_directSum_weil_sum_additivity
#print axioms jensenLimitFn_binomConv_mul
#print axioms dedekindQuad_polya_bridge_and_jensen_rh_grh

end ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
