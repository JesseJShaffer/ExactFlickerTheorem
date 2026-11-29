module

public import RiemannHypothesis.Research.DirichletEulerTailGRHBridge
public import RiemannHypothesis.Research.EstermannSplitAbelEngine
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SGCounter

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHigherCosineStripPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletEulerTailGRHBridge

@[expose] public section

/-- For each nonprincipal real character the real half-line starting at
`1 - 1/(1100 log(3N))` contains at most one zero, counting multiplicity. -/
theorem dirichletL_real_siegel_zero_at_most_one_simple_1100 {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    (∀ β : ℝ, 1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ β →
      DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ) = 1) ∧
    (∀ β₁ β₂ : ℝ, 1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ β₁ →
      1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ β₂ →
      DirichletCharacter.LFunction χ (β₁ : ℂ) = 0 →
      DirichletCharacter.LFunction χ (β₂ : ℂ) = 0 → β₁ = β₂) := by
  have hN2 : 2 ≤ N := two_le_of_char_ne_one hχ
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  let L_0 : ℝ := Real.log (3 * (N : ℝ))
  have hL_gt : (5 / 3 : ℝ) < L_0 :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by linarith))
  have hL_pos : 0 < L_0 := by linarith
  have hL_eq : Real.log ((N : ℝ) * (|(0 : ℝ)| + 3)) = L_0 := by simp [L_0, mul_comm]
  set δ : ℝ := 1 / (1000 * L_0)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 1600 := by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hσ_le500 : σ ≤ 1 + 1 / 500 := by linarith
  have hinv_eq : 1 / (σ - 1) = 1000 * L_0 := by
    rw [show σ - 1 = δ by dsimp only [σ]; ring]
    dsimp only [δ]; rw [one_div, inv_div]; ring
  have hinv_le : 1 / (σ - 1) ≤ 1000 * Real.log ((N : ℝ) * (|(0 : ℝ)| + 3)) := by
    rw [hL_eq, hinv_eq]
  have hreal := dirichlet_real_one_add_logDeriv_nonneg hχ2 hσ1
  have htriv := trivChar_neg_logDeriv_re_le_zeta (N := N) hσ1
  have hzeta := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 (by linarith : σ ≤ 1 + 1 / 30)
  have hterm1_bound : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)).re ≤
      (1000 + 12 / 5) * L_0 := by
    have h4 : (4 : ℝ) ≤ (12 / 5) * L_0 := by linarith
    linarith only [htriv, hzeta, hinv_eq, h4]
  have hlt_one {β : ℝ} (hz : DirichletCharacter.LFunction χ (β : ℂ) = 0) : β < 1 := by
    by_contra! h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simpa using h) hz
  have hβ_in {β : ℝ} (hlo : 1 - 1 / (1100 * L_0) ≤ β) (hlt : β < 1) :
      (β : ℂ) ∈ Metric.closedBall (σ : ℂ) (2 / 5) ∧
        (11000 / 21 : ℝ) * L_0 ≤ 1 / (σ - β) := by
    constructor
    · have hnear : 1 - β < 1 / 1000 := (by linarith : 1 - β ≤ 1 / (1100 * L_0)).trans_lt
        (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
      rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonpos (by linarith)]
      linarith
    · rw [show σ - β = 1 / (1000 * L_0) + (1 - β) by dsimp only [σ, δ]; ring]
      have hbound := inv_delta_add_one_sub_ge (D := 1000) (R_s := 1100) (L := L_0)
        (β := β) (by norm_num) (by norm_num) hL_pos hlt hlo
      convert hbound using 1
      ring
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.ball (σ : ℂ) 1) :=
    (LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _)
  have hf0 : DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
  constructor
  · intro β hlo hz0
    have hlt := hlt_one hz0
    obtain ⟨hcb, h1_lb⟩ := hβ_in hlo hlt
    have hord1 : 1 ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat :=
      one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
        (Metric.closedBall_subset_ball (by norm_num) hcb) hz0
    have hord_lt2 : (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat < 2 := by
      by_contra hge2
      have hge2' : (2 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat := by
        exact_mod_cast not_lt.mp hge2
      have hL0 := dirichletL_re_neg_logDeriv_R45 (D_max := 1000) hN2 hχ hσ1 hσ_le500
        (y := 0) (t := 0) (by simp) hinv_le 16 (by norm_num) 42 (by norm_num) {(β : ℂ)} (fun ρ hρ => by
          rw [Finset.mem_singleton] at hρ; subst hρ; simpa using ⟨hcb, hz0⟩)
      simp only [Complex.ofReal_zero, mul_zero, add_zero, Finset.sum_singleton, hL_eq] at hL0
      have hre_β : (1 / ((σ : ℂ) - (β : ℂ))).re = 1 / (σ - β) := by
        simpa using (re_inv_sub_same_im (σ := σ) (β := β) (t := 0))
      rw [hre_β] at hL0
      have hpos : 0 < 1 / (σ - β) := by linarith
      have hmul : 2 * (1 / (σ - β)) ≤
          ((analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat : ℝ) * (1 / (σ - β)) := by
        nlinarith only [hge2', hpos]
      linarith only [hreal, hterm1_bound, hL0, hmul, h1_lb, hL_pos]
    have hord_eq1 : (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hord_lt2) hord1
    have hnt := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hf
      (convex_ball (σ : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos)
      (Metric.closedBall_subset_ball (by norm_num) hcb)
      ((hf (σ : ℂ) (Metric.mem_ball_self one_pos)).analyticOrderAt_eq_zero.mpr hf0 ▸
        WithTop.coe_ne_top)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
    rw [← hk] at hord_eq1 ⊢
    simp only [ENat.toNat_natCast] at hord_eq1
    rw [hord_eq1]; rfl
  · intro β₁ β₂ hlo1 hlo2 hz1 hz2
    have hlt1 := hlt_one hz1
    have hlt2 := hlt_one hz2
    by_contra hne
    have hneC : (β₁ : ℂ) ≠ (β₂ : ℂ) := fun h => hne (by exact_mod_cast h)
    obtain ⟨hcb1, h1_lb1⟩ := hβ_in hlo1 hlt1
    obtain ⟨hcb2, h1_lb2⟩ := hβ_in hlo2 hlt2
    have hord1 : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β₁ : ℂ)).toNat := by
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
        (Metric.closedBall_subset_ball (by norm_num) hcb1) hz1
    have hord2 : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β₂ : ℂ)).toNat := by
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
        (Metric.closedBall_subset_ball (by norm_num) hcb2) hz2
    have hL0 := dirichletL_re_neg_logDeriv_R45 (D_max := 1000) hN2 hχ hσ1 hσ_le500
      (y := 0) (t := 0) (by simp) hinv_le 16 (by norm_num) 42 (by norm_num) {(β₁ : ℂ), (β₂ : ℂ)} (fun ρ hρ => by
        rcases Finset.mem_insert.mp hρ with rfl | h2
        · simpa using ⟨hcb1, hz1⟩
        · rw [Finset.mem_singleton] at h2; subst h2; simpa using ⟨hcb2, hz2⟩)
    simp only [Complex.ofReal_zero, mul_zero, add_zero, hL_eq] at hL0
    rw [Finset.sum_pair hneC] at hL0
    have hre1 : (1 / ((σ : ℂ) - (β₁ : ℂ))).re = 1 / (σ - β₁) := by
      simpa using (re_inv_sub_same_im (σ := σ) (β := β₁) (t := 0))
    have hre2 : (1 / ((σ : ℂ) - (β₂ : ℂ))).re = 1 / (σ - β₂) := by
      simpa using (re_inv_sub_same_im (σ := σ) (β := β₂) (t := 0))
    rw [hre1, hre2] at hL0
    have hpos1 : 0 < 1 / (σ - β₁) := by linarith
    have hpos2 : 0 < 1 / (σ - β₂) := by linarith
    have hsum_lb : 1 / (σ - β₁) + 1 / (σ - β₂) ≤
        ((analyticOrderAt (DirichletCharacter.LFunction χ) (β₁ : ℂ)).toNat : ℝ) * (1 / (σ - β₁)) +
          ((analyticOrderAt (DirichletCharacter.LFunction χ) (β₂ : ℂ)).toNat : ℝ) * (1 / (σ - β₂)) := by
      nlinarith only [hord1, hord2, hpos1, hpos2]
    linarith only [hreal, hterm1_bound, hL0, hsum_lb, h1_lb1, h1_lb2, hL_pos]

/-- One endpoint value tests the entire closed real interval from that endpoint to one. -/
theorem dirichletL_no_real_zero_iff_endpoint_pos_1100 {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1)
    {b : ℝ} (hb : 1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ b) (hb1 : b ≤ 1) :
    (∀ x ∈ Set.Icc b 1, DirichletCharacter.LFunction χ (x : ℂ) ≠ 0) ↔
    0 < (DirichletCharacter.LFunction χ (b : ℂ)).re := by
  let F := DirichletCharacter.LFunction χ
  let f : ℝ → ℝ := fun x => (F (x : ℂ)).re
  have hcont : Continuous f := Complex.continuous_re.comp
    ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  have hcast (x : ℝ) : (f x : ℂ) = F (x : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (EstermannSplitAbelEngine.LFunction_im_eq_zero_of_real hχ hχ2 x).symm
  have hzero (x : ℝ) : f x = 0 ↔ F (x : ℂ) = 0 := by rw [← hcast]; simp
  have h1 : 0 < f 1 := by simpa [f, F] using EstermannSplitAbelEngine.LFunction_apply_one_re_pos hχ hχ2
  obtain ⟨hsimple, hunique⟩ := dirichletL_real_siegel_zero_at_most_one_simple_1100 hχ2 hχ
  constructor
  · intro hfree
    change 0 < f b
    by_contra! h
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hb1 hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f b) (f 1) from ⟨h, h1.le⟩)
    exact hfree x hx ((hzero x).mp hx0)
  · intro hpos x hx hx0
    change 0 < f b at hpos
    have hxz := (hzero x).mpr hx0
    have hleft : b < x := lt_of_le_of_ne hx.1 (fun he => hpos.ne' (he ▸ hxz))
    have hright : x < 1 := lt_of_le_of_ne hx.2 (fun he => h1.ne' (he ▸ hxz))
    have hnonneg (t : ℝ) (ht : t ∈ Set.Icc b 1) : 0 ≤ f t := by
      by_contra! hneg
      obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht.1 hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f t) (f b) from ⟨hneg.le, hpos.le⟩)
      obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc ht.2 hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f t) (f 1) from ⟨hneg.le, h1.le⟩)
      have huv := hunique u v (hb.trans hu.1) ((hb.trans ht.1).trans hv.1)
        ((hzero u).mp hu0) ((hzero v).mp hv0)
      have hut : u = t := le_antisymm hu.2 (huv ▸ hv.1)
      exact hneg.ne (hut ▸ hu0)
    have hmin : IsLocalMin f x := by
      filter_upwards [Icc_mem_nhds hleft hright] with t ht
      exact hxz ▸ hnonneg t ht
    have ha : AnalyticAt ℂ F (x : ℂ) := LFunction_analyticOnNhd_univ hχ _ (Set.mem_univ _)
    have hd := ha.differentiableAt.hasDerivAt
    have hreal := hd.real_of_complex
    have hre : (deriv F (x : ℂ)).re = 0 := hmin.hasDerivAt_eq_zero hreal
    have hder : deriv F (x : ℂ) = 0 := by
      have hcmp := hreal.ofReal_comp
      change HasDerivAt (fun t : ℝ => (f t : ℂ)) _ x at hcmp
      simp_rw [hcast] at hcmp
      rw [hd.comp_ofReal.unique hcmp, hre, Complex.ofReal_zero]
    have hord : analyticOrderAt (deriv F) (x : ℂ) = 0 := analyticOrderAt_deriv_of_pos ha
      (n := 0) (by simpa using hsimple x (hb.trans hx.1) hx0)
    exact (ha.deriv.analyticOrderAt_eq_zero.mp hord) hder

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SGCounter
