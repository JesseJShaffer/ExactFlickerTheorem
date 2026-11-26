module

public import RiemannHypothesis.Research.BorelLocalZeroDensityEngine
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.NumberTheory.LSeries.Deriv

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BorelDensityAndCauchyDerivativeEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.BorelLocalZeroDensityEngine

@[expose] public section

/-!
# Peeled Borel–Carathéodory Cauchy `k`-th Derivative Engine (`GRH32`, Part 2b)

Provides the peeled `k`-th derivative representation via `MeromorphicOn.extract_zeros_poles` and
`Complex.borelCaratheodory_zero`, plus `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`:
1. `borel_caratheodory_peeled_iteratedDeriv_decomp`: universal complex-analytic decomposition of
   `(-1)^k / k! * iteratedDeriv k (-f'/f) s₀` into poles in `closedBall s₀ (R / 2)` plus a Cauchy
   bound on the circle `‖z‖ = R / 3`.
2. `dirichletL_peeled_iteratedDeriv_decomp`: specialization to `DirichletCharacter.LFunction ψ`
   at `s₀ = (1 + δ) + I * y` (`0 < δ ≤ 1 / 30`, `N ≥ 2`, `ψ ≠ 1`), including the `400 * L`
   full-disk multiplicity bound and the explicit Cauchy bound.
-/

private lemma hasDerivAt_finset_prod_one_sub_div {S : Finset ℂ} (hS0 : ∀ u ∈ S, u ≠ 0)
    (d : ℂ → ℕ) {z : ℂ} (hz : ∀ u ∈ S, z ≠ u) :
    HasDerivAt (fun w => ∏ u ∈ S, (1 - w / u) ^ d u)
      ((∏ u ∈ S, (1 - z / u) ^ d u) * ∑ u ∈ S, (d u : ℂ) * (-(1 / (u - z)))) z := by
  induction S using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert u s hu ih =>
    have hu0 : u ≠ 0 := hS0 u (Finset.mem_insert_self u s)
    have huz : z ≠ u := hz u (Finset.mem_insert_self u s)
    have hsu_ne0 : u - z ≠ 0 := sub_ne_zero.mpr huz.symm
    have hs_ih := ih (fun v hv => hS0 v (Finset.mem_insert_of_mem hv))
      (fun v hv => hz v (Finset.mem_insert_of_mem hv))
    have hlin : HasDerivAt (fun w => 1 - w / u) (-(1 / u)) z := by
      have h1 := (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const u)
      exact h1.congr_deriv (by simp)
    have hpow : HasDerivAt (fun w => (1 - w / u) ^ d u)
        ((1 - z / u) ^ d u * ((d u : ℂ) * (-(1 / (u - z))))) z := by
      rcases d u with _ | m
      · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero]
        exact hasDerivAt_const z (1 : ℂ)
      · have h1zu : 1 - z / u = (u - z) / u := by field_simp [hu0]
        refine (hlin.pow (m + 1)).congr_deriv ?_
        rw [Nat.add_sub_cancel, pow_succ (1 - z / u) m, h1zu]
        push_cast
        have hrat : ((u - z) / u) * -(1 / (u - z)) = -(1 / u) := by
          field_simp [hu0, hsu_ne0]
        calc (↑m + 1 : ℂ) * ((u - z) / u) ^ m * -(1 / u)
            = ((u - z) / u) ^ m * ((↑m + 1 : ℂ) * -(1 / u)) := by ring
          _ = ((u - z) / u) ^ m * ((↑m + 1 : ℂ) * (((u - z) / u) * -(1 / (u - z)))) := by
              rw [hrat]
          _ = ((u - z) / u) ^ m * ((u - z) / u) * ((↑m + 1 : ℂ) * -(1 / (u - z))) := by ring
    have hmul := hpow.mul hs_ih
    simp_rw [Finset.prod_insert hu, Finset.sum_insert hu]
    refine hmul.congr_deriv ?_
    ring

private lemma iteratedDeriv_inv_sub (k : ℕ) (u : ℂ) :
    ∀ z : ℂ, z ≠ u →
      iteratedDeriv k (fun w : ℂ => (u - w)⁻¹) z =
        (Nat.factorial k : ℂ) * (u - z) ^ (-(k + 1 : ℤ)) := by
  induction k with
  | zero =>
    intro z _
    simp [zpow_neg]
  | succ k ih =>
    intro z hzu
    have hU : IsOpen {w : ℂ | w ≠ u} := isOpen_ne
    have hzU : z ∈ {w : ℂ | w ≠ u} := hzu
    have hev : iteratedDeriv k (fun w : ℂ => (u - w)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ => (Nat.factorial k : ℂ) * (u - w) ^ (-(k + 1 : ℤ)) :=
      Filter.eventually_of_mem (hU.mem_nhds hzU) fun w hw => ih w hw
    have hlin : HasDerivAt (fun w : ℂ => u - w) (-1) z :=
      ((hasDerivAt_const z u).sub (hasDerivAt_id z)).congr_deriv (by simp)
    have hz_ne0 : u - z ≠ 0 := sub_ne_zero.mpr hzu.symm
    have hzpow_eq : ∀ (x : ℂ) (n : ℕ), x ^ (-(n : ℤ)) = (x⁻¹) ^ n := fun x n => by
      rw [zpow_neg, zpow_natCast, inv_pow]
    have hev_zpow : (fun w : ℂ => (Nat.factorial k : ℂ) * (u - w) ^ (-(k + 1 : ℤ))) =ᶠ[𝓝 z]
        fun w : ℂ => (Nat.factorial k : ℂ) * ((u - w)⁻¹) ^ (k + 1) := by
      refine Filter.eventually_of_mem (hU.mem_nhds hzU) fun w _ => ?_
      dsimp only
      rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, hzpow_eq]
    have hpow_inv : HasDerivAt (fun w : ℂ => (Nat.factorial k : ℂ) * ((u - w)⁻¹) ^ (k + 1))
        ((Nat.factorial (k + 1) : ℂ) * ((u - z)⁻¹) ^ (k + 2)) z := by
      have hinv := (hlin.inv hz_ne0).pow (k + 1) |>.const_mul (Nat.factorial k : ℂ)
      refine hinv.congr_deriv ?_
      have hsq : ((u - z)⁻¹) ^ k * (-(-1) / (u - z) ^ 2) = ((u - z)⁻¹) ^ (k + 2) := by
        rw [neg_neg, one_div, ← inv_pow (u - z) 2, ← pow_add]
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      calc (Nat.factorial k : ℂ) * (((k + 1 : ℕ) : ℂ) * ((u - z)⁻¹) ^ k * (-(-1) / (u - z) ^ 2))
          = (Nat.factorial k : ℂ) * ((k + 1 : ℕ) : ℂ) * (((u - z)⁻¹) ^ k * (-(-1) / (u - z) ^ 2)) := by
            ring
        _ = ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) * ((u - z)⁻¹) ^ (k + 2) := by
            rw [hsq]; ring
    have hpow := (hev_zpow.hasDerivAt_iff).mpr hpow_inv
    have hzpow_rhs : (Nat.factorial (k + 1) : ℂ) * (u - z) ^ (-(↑(k + 1) + 1 : ℤ)) =
        (Nat.factorial (k + 1) : ℂ) * ((u - z)⁻¹) ^ (k + 2) := by
      rw [show -(↑(k + 1) + 1 : ℤ) = -((k + 2 : ℕ) : ℤ) by push_cast; ring, hzpow_eq]
    rw [iteratedDeriv_succ, hev.deriv_eq, hpow.deriv, ← hzpow_rhs]

private lemma iteratedDeriv_comp_const_add (k : ℕ) (F : ℂ → ℂ) (s₀ : ℂ) :
    ∀ z : ℂ, iteratedDeriv k (fun w => F (s₀ + w)) z = iteratedDeriv k F (s₀ + z) := by
  induction k generalizing F with
  | zero => intro z; simp
  | succ k ih =>
    intro z
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have h1 : deriv (iteratedDeriv k fun w => F (s₀ + w)) z =
        deriv (fun w => iteratedDeriv k F (s₀ + w)) z :=
      congrFun (congrArg deriv (funext fun w => ih F w)) z
    rw [h1]
    have heq : (fun w => iteratedDeriv k F (s₀ + w)) = (iteratedDeriv k F) ∘ (fun w => s₀ + w) := rfl
    rw [heq]
    by_cases hd : DifferentiableAt ℂ (iteratedDeriv k F) (s₀ + z)
    · have hlin : HasDerivAt (fun w : ℂ => s₀ + w) 1 z :=
        ((hasDerivAt_const z s₀).add (hasDerivAt_id z)).congr_deriv (by simp)
      exact ((hd.hasDerivAt.comp z hlin).congr_deriv (mul_one _)).deriv
    · have hd' : ¬ DifferentiableAt ℂ ((iteratedDeriv k F) ∘ (fun w => s₀ + w)) z := by
        intro hc
        have hc' : DifferentiableAt ℂ ((iteratedDeriv k F) ∘ (fun w => s₀ + w)) (-s₀ + (s₀ + z)) := by
          simpa [neg_add_cancel_left] using hc
        have hlin : DifferentiableAt ℂ (fun w : ℂ => -s₀ + w) (s₀ + z) :=
          (differentiableAt_const _).add differentiableAt_id
        have hc2 := hc'.comp (s₀ + z) hlin
        have heqf : ((iteratedDeriv k F ∘ fun w => s₀ + w) ∘ fun w => -s₀ + w) =
            iteratedDeriv k F := by funext w; simp
        rw [heqf] at hc2
        exact hd hc2
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd']

/-- **General Peeled Borel–Carathéodory Cauchy `k`-th Derivative Decomposition:**
    On `ball s₀ R₁`, factoring `f(s₀ + z) = P(z) * h(0) * exp(L(z))` over the zero Finset
    `Z_all ⊆ closedBall s₀ (R / 2)` gives for ALL `k : ℕ`:
    `‖((-1)^k / k!) * iteratedDeriv k (-f'/f) s₀ + ∑ ρ ∈ Z_all, m_ρ * (s₀ - ρ)^(-(k+1))‖`
    `≤ (k + 1) * (4 * Real.log (2 * M / ‖f s₀‖)) / (R / 3)^(k + 1)`. -/
public theorem borel_caratheodory_peeled_iteratedDeriv_decomp {f : ℂ → ℂ} {s₀ : ℂ} {R R₁ M : ℝ}
    (hR : 0 < R) (hRR₁ : R < R₁) (hf : AnalyticOnNhd ℂ f (Metric.ball s₀ R₁))
    (hf0 : f s₀ ≠ 0) (hM : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M) :
    ∃ Z_all : Finset ℂ,
      (∀ ρ ∈ Z_all, ρ ∈ Metric.closedBall s₀ (R / 2) ∧ f ρ = 0 ∧
        1 ≤ (analyticOrderAt f ρ).toNat) ∧
      (∀ ρ ∈ Metric.closedBall s₀ (R / 2), f ρ = 0 → ρ ∈ Z_all) ∧
      ∀ k : ℕ,
        ‖((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
            iteratedDeriv k (fun w => -deriv f w / f w) s₀ +
          ∑ ρ ∈ Z_all, ((analyticOrderAt f ρ).toNat : ℂ) * (s₀ - ρ) ^ (-(k + 1 : ℤ))‖ ≤
            (k + 1 : ℝ) * (4 * Real.log (2 * M / ‖f s₀‖)) / (R / 3 : ℝ) ^ (k + 1) := by
  set r : ℝ := R / 2
  have hr : 0 < r := by positivity
  set R' : ℝ := (R + R₁) / 2
  have hRR' : R < R' := by dsimp only [R']; linarith
  have hR'R₁ : R' < R₁ := by dsimp only [R']; linarith
  have hR' : 0 < R' := by dsimp only [R']; linarith
  have hrR' : r < R' := by dsimp only [r, R']; linarith
  set g : ℂ → ℂ := fun z => f (s₀ + z)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R₁) := fun z hz =>
    (hf (s₀ + z) (by simpa [Metric.mem_ball, dist_eq_norm, dist_zero_right] using hz)).comp
      (analyticAt_const.add analyticAt_id)
  have hg0 : g 0 ≠ 0 := by simpa [g] using hf0
  have hg_an_R' : AnalyticOnNhd ℂ g (Metric.ball 0 R') :=
    hg_an.mono (Metric.ball_subset_ball hR'R₁.le)
  have hg_mer_cb : MeromorphicOn g (Metric.closedBall 0 R') :=
    (hg_an.mono (Metric.closedBall_subset_ball hR'R₁)).meromorphicOn
  set D := MeromorphicOn.divisor g (Metric.ball 0 R')
  have hD_fin : D.support.Finite := hg_mer_cb.divisor_ball_support_finite
  have hD_nn : ∀ u : ℂ, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_an_R' u
  have hord_ne_top : ∀ u : (Metric.ball (0 : ℂ) R'), meromorphicOrderAt g u ≠ ⊤ := fun ⟨u, hu⟩ => by
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R' := Metric.mem_ball_self hR'
    have hord0 : analyticOrderAt g 0 ≠ ⊤ := by
      rw [(hg_an_R' 0 h0_mem).analyticOrderAt_eq_zero.mpr hg0]; exact WithTop.coe_ne_top
    have hne := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hg_an_R'
      (convex_ball 0 R').isPreconnected h0_mem hu hord0
    rw [(hg_an_R' u hu).meromorphicOrderAt_eq]; simpa using hne
  obtain ⟨h_nz, h_nz_an, h_nz_ne, h_codis⟩ :=
    hg_an_R'.meromorphicOn.extract_zeros_poles hord_ne_top hD_fin
  set S_fin : Finset ℂ := hD_fin.toFinset
  have h_finprod_eq : ∀ z : ℂ, (∏ᶠ u, (fun w => w - u) ^ D u) z =
      ∏ u ∈ S_fin, (z - u) ^ (D u).toNat := fun z => by
    have hsupp : (fun u => (fun w => w - u) ^ D u).mulSupport ⊆ S_fin := by
      rw [Function.FactorizedRational.mulSupport]
      intro u hu; exact hD_fin.mem_toFinset.mpr hu
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_apply]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [Pi.pow_apply]
    exact (congrArg ((z - u) ^ ·) (Int.toNat_of_nonneg (hD_nn u)).symm).trans (zpow_natCast _ _)
  have h_eq_ball : ∀ z ∈ Metric.ball (0 : ℂ) R',
      g z = (∏ u ∈ S_fin, (z - u) ^ (D u).toNat) * h_nz z := fun z hz => by
    have h_rhs_cont : ContinuousOn (fun w => (∏ u ∈ S_fin, (w - u) ^ (D u).toNat) * h_nz w)
        (Metric.ball 0 R') :=
      ((continuous_finsetProd _ fun _ _ => (continuous_id.sub continuous_const).pow _).continuousOn).mul
        h_nz_an.continuousOn
    have hev : ∀ᶠ w in 𝓝[≠] z, g w = (∏ u ∈ S_fin, (w - u) ^ (D u).toNat) * h_nz w := by
      have h1 := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp h_codis z hz
      filter_upwards [h1, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)] with w hw hw_mem
      have hww : g w = (∏ᶠ u, (fun x => x - u) ^ D u) w * h_nz w := hw hw_mem
      rwa [h_finprod_eq w] at hww
    exact tendsto_nhds_unique_of_eventuallyEq
      (((hg_an_R'.continuousOn z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left
        nhdsWithin_le_nhds)
      (((h_rhs_cont z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left
        nhdsWithin_le_nhds) hev
  set Z₁ : Finset ℂ := S_fin.filter (fun u => ‖u‖ ≤ r)
  set Z₂ : Finset ℂ := S_fin.filter (fun u => r < ‖u‖)
  have hD_zero_at_0 : D 0 = 0 := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' (Metric.mem_ball_self hR'),
      (hg_an_R' 0 (Metric.mem_ball_self hR')).analyticOrderAt_eq_zero.mpr hg0]
    simp
  have hZ₁_ne0 : ∀ u ∈ Z₁, u ≠ 0 := fun u hu h0 => by
    subst h0; exact (hD_fin.mem_toFinset.mp (Finset.mem_filter.mp hu).1) hD_zero_at_0
  set P : ℂ → ℂ := fun z => ∏ u ∈ Z₁, (1 - z / u) ^ (D u).toNat
  set C_sc : ℂ := ∏ u ∈ Z₁, (-u) ^ (D u).toNat
  set Q : ℂ → ℂ := fun z => ∏ u ∈ Z₂, (z - u) ^ (D u).toNat
  set h : ℂ → ℂ := fun z => C_sc * Q z * h_nz z
  have hC_ne0 : C_sc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu =>
    pow_ne_zero _ (neg_ne_zero.mpr (hZ₁_ne0 u hu))
  have hg_fac : ∀ z ∈ Metric.ball (0 : ℂ) R', g z = P z * h z := fun z hz => by
    have hdisj : Disjoint Z₁ Z₂ := Finset.disjoint_filter.mpr fun u _ h1 h2 => not_lt.mpr h1 h2
    have hunion : Z₁ ∪ Z₂ = S_fin := by
      ext u; simp only [Z₁, Z₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hu; rcases le_or_gt ‖u‖ r with h | h <;> [exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩]
    have hZ₁_eq : ∏ u ∈ Z₁, (z - u) ^ (D u).toNat = P z * C_sc := by
      dsimp only [P, C_sc]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu => ?_
      have hu0 := hZ₁_ne0 u hu
      rw [← mul_pow]; congr 1; field_simp [hu0]; ring
    rw [h_eq_ball z hz, ← hunion, Finset.prod_union hdisj, hZ₁_eq]
    dsimp only [h]; ring
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball 0 R') :=
    ((analyticOnNhd_const.mul (DifferentiableOn.analyticOnNhd (fun z _ =>
      (Differentiable.differentiableAt (by fun_prop)).differentiableWithinAt) Metric.isOpen_ball)).mul
      h_nz_an)
  have hh0 : h 0 = f s₀ := by
    have hP0 : P 0 = 1 := by simp [P]
    have hg0_eq := hg_fac 0 (Metric.mem_ball_self hR')
    rw [hP0, one_mul] at hg0_eq
    simpa [g] using hg0_eq.symm
  have hh_nz_r : ∀ z ∈ Metric.ball (0 : ℂ) r, h z ≠ 0 := fun z hz => by
    have hzR' : z ∈ Metric.ball (0 : ℂ) R' := Metric.ball_subset_ball hrR'.le hz
    have hQ_ne0 : Q z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu => by
      have hur : r < ‖u‖ := (Finset.mem_filter.mp hu).2
      have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact pow_ne_zero _ (sub_ne_zero.mpr fun hzu => by rw [hzu] at hzr; linarith)
    exact mul_ne_zero (mul_ne_zero hC_ne0 hQ_ne0) (h_nz_ne ⟨z, hzR'⟩)
  have hh_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖h z‖ ≤ M := by
    have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R), ‖h z‖ ≤ M := fun z hz => by
      rw [frontier_ball 0 hR.ne', Metric.mem_sphere, dist_zero_right] at hz
      have hzR' : z ∈ Metric.ball (0 : ℂ) R' := (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
      have hg_le : ‖g z‖ ≤ M := hM (s₀ + z) (by simp [Metric.mem_closedBall, dist_eq_norm, hz])
      have hP_ge1 : 1 ≤ ‖P z‖ := by
        dsimp only [P]; rw [norm_prod]
        refine Finset.prod_induction (fun u => ‖(1 - z / u) ^ (D u).toNat‖)
          (fun x => 1 ≤ x) (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl
          fun u hu => ?_
        have hu_le : ‖u‖ ≤ r := (Finset.mem_filter.mp hu).2
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (hZ₁_ne0 u hu)
        have h1z : 1 ≤ ‖1 - z / u‖ := by
          have htri := norm_sub_norm_le (z / u) 1
          rw [norm_sub_rev, norm_one, norm_div, hz] at htri
          have hR_ge : 2 ≤ R / ‖u‖ := by rw [le_div_iff₀ hu_pos]; dsimp only [r] at hu_le; linarith
          linarith
        rw [norm_pow]; exact one_le_pow₀ h1z
      have hg_fac_z := hg_fac z hzR'
      rw [hg_fac_z, norm_mul] at hg_le
      nlinarith [norm_nonneg (h z)]
    have h_diff_cb : DifferentiableOn ℂ h (Metric.closedBall 0 R) :=
      (hh_an.mono (Metric.closedBall_subset_ball hRR')).differentiableOn
    exact fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      ⟨h_diff_cb.mono Metric.ball_subset_closedBall, by rw [closure_ball 0 hR.ne']; exact h_diff_cb.continuousOn⟩
      hfront (by rwa [closure_ball 0 hR.ne'])
  have hlog_diff : DifferentiableOn ℂ (fun z => deriv h z / h z) (Metric.ball 0 r) := by
    have hh_diff_r : DifferentiableOn ℂ h (Metric.ball 0 r) :=
      (hh_an.mono (Metric.ball_subset_ball hrR'.le)).differentiableOn
    exact (hh_diff_r.deriv Metric.isOpen_ball).div hh_diff_r hh_nz_r
  obtain ⟨L, hL0, hL_deriv⟩ := hlog_diff.isExactOn_ball.with_val_at 0 0
  have hL_exp : ∀ z ∈ Metric.ball (0 : ℂ) r, h z = h 0 * Complex.exp (L z) := by
    have hquot_diff : DifferentiableOn ℂ (fun z => h z * Complex.exp (-L z)) (Metric.ball 0 r) :=
      fun z hz => ((hh_an z (Metric.ball_subset_ball hrR'.le hz)).differentiableAt.mul
        (hL_deriv z hz).differentiableAt.neg.cexp).differentiableWithinAt
    have hderiv_0 : ∀ z ∈ Metric.ball (0 : ℂ) r,
        deriv (fun w => h w * Complex.exp (-L w)) z = 0 := fun z hz => by
      have hh_at := (hh_an z (Metric.ball_subset_ball hrR'.le hz)).differentiableAt.hasDerivAt
      have hL_at := (hL_deriv z hz).neg.cexp
      have hnz := hh_nz_r z hz
      exact (hh_at.mul hL_at).deriv.trans (by field_simp [hnz]; ring)
    intro z hz
    have h1 := (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
      hquot_diff hderiv_0 hz (Metric.mem_ball_self hr))
    rw [hL0, neg_zero, Complex.exp_zero, mul_one] at h1
    calc h z = h z * Complex.exp (-L z) * Complex.exp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h 0 * Complex.exp (L z) := by rw [h1]
  set M_bc : ℝ := Real.log (2 * M / ‖f s₀‖)
  have hM_bc_pos : 0 < M_bc := by
    have hf0_le_M : ‖f s₀‖ ≤ M := hM s₀ (Metric.mem_closedBall_self hR.le)
    have h2 : 2 ≤ 2 * M / ‖f s₀‖ := by rw [le_div_iff₀ (norm_pos_iff.mpr hf0)]; linarith
    exact lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) h2)
  have hL_maps : Set.MapsTo L (Metric.ball 0 r) {z | z.re ≤ M_bc} := fun z hz => by
    simp only [Set.mem_ofPred_eq]
    have hM_nn : 0 ≤ M := (norm_nonneg (f s₀)).trans (hM s₀ (Metric.mem_closedBall_self hR.le))
    have hle := hh_bound z (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by dsimp only [r]; linarith) hz))
    rw [hL_exp z hz, norm_mul, Complex.norm_exp, hh0] at hle
    have hexp_le : Real.exp (L z).re ≤ 2 * M / ‖f s₀‖ := by
      rw [le_div_iff₀ (norm_pos_iff.mpr hf0)]
      calc Real.exp (L z).re * ‖f s₀‖ = ‖f s₀‖ * Real.exp (L z).re := mul_comm _ _
        _ ≤ M := hle
        _ ≤ 2 * M := by linarith
    exact Real.exp_le_exp.mp (hexp_le.trans_eq (Real.exp_log (by
      have := (norm_pos_iff.mpr hf0).trans_le (hM s₀ (Metric.mem_closedBall_self hR.le))
      exact div_pos (by linarith) (norm_pos_iff.mpr hf0))).symm)
  have hL_diff_r : DifferentiableOn ℂ L (Metric.ball 0 r) := fun z hz =>
    (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hBC_ball : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖L z‖ ≤ 2 * M_bc * ‖z‖ / (r - ‖z‖) :=
    fun z hz => Complex.borelCaratheodory_zero hM_bc_pos hL_diff_r hL_maps hr hz hL0
  set Z_all : Finset ℂ := Z₁.image (fun u => s₀ + u)
  have hZ_all_props : ∀ ρ ∈ Z_all, ρ ∈ Metric.closedBall s₀ (R / 2) ∧ f ρ = 0 ∧
      1 ≤ (analyticOrderAt f ρ).toNat := fun ρ hρ => by
    obtain ⟨u, huZ, rfl⟩ := Finset.mem_image.mp hρ
    have hu_le : ‖u‖ ≤ r := (Finset.mem_filter.mp huZ).2
    have hu_supp := hD_fin.mem_toFinset.mp (Finset.mem_filter.mp huZ).1
    have huR' : u ∈ Metric.ball 0 R' := (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
    have hgu0 : g u = 0 := by
      by_contra hne
      have hDu0 : D u = 0 := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' huR',
          (hg_an_R' u huR').analyticOrderAt_eq_zero.mpr hne]; simp
      exact hu_supp hDu0
    have hord_ge1 : 1 ≤ (analyticOrderAt f (s₀ + u)).toNat :=
      one_le_analyticOrderAt_toNat_of_zero (hR.trans hRR₁) hf hf0
        (by simpa [Metric.mem_ball, dist_eq_norm, dist_zero_right] using
          (by dsimp only [r] at hu_le; linarith : ‖u‖ < R₁)) hgu0
    exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_le, hgu0, hord_ge1⟩
  have hord_Z₁ : ∀ u ∈ Z₁, (D u).toNat = (analyticOrderAt f (s₀ + u)).toNat := fun u hu => by
    have hu_le : ‖u‖ ≤ r := (Finset.mem_filter.mp hu).2
    have huR' : u ∈ Metric.ball 0 R' := (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
    have hord_eq : analyticOrderAt g u = analyticOrderAt f (s₀ + u) := by
      have hlin_an : AnalyticAt ℂ (fun z : ℂ => s₀ + z) u := analyticAt_const.add analyticAt_id
      have hlin_deriv : deriv (fun z : ℂ => s₀ + z) u = 1 :=
        ((hasDerivAt_const u s₀).add (hasDerivAt_id u)).congr_deriv (by simp) |>.deriv
      exact analyticOrderAt_comp_of_deriv_ne_zero (𝕜 := ℂ) (f := f) hlin_an (by rw [hlin_deriv]; exact one_ne_zero)
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' huR', hord_eq]
    have hnt := hord_ne_top ⟨u, huR'⟩
    rw [(hg_an_R' u huR').meromorphicOrderAt_eq, hord_eq] at hnt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
    rw [← hm]; simp
  have hZ_all_mem : ∀ ρ ∈ Metric.closedBall s₀ (R / 2), f ρ = 0 → ρ ∈ Z_all := fun ρ hρ_cb hρ0 => by
    set u : ℂ := ρ - s₀
    have hu_le : ‖u‖ ≤ r := by simpa [u, r, Metric.mem_closedBall, dist_eq_norm] using hρ_cb
    have huR' : u ∈ Metric.ball 0 R' := Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
    have hgu0 : g u = 0 := by simpa [g, u] using hρ0
    have huR₁ : u ∈ Metric.ball 0 R₁ := Metric.ball_subset_ball hR'R₁.le huR'
    have hord_ge1 : 1 ≤ (analyticOrderAt g u).toNat :=
      one_le_analyticOrderAt_toNat_of_zero (hR.trans hRR₁) hg_an hg0 huR₁ hgu0
    have hDu0 : D u ≠ 0 := fun h0 => by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' huR'] at h0
      have hnt := hord_ne_top ⟨u, huR'⟩
      rw [(hg_an_R' u huR').meromorphicOrderAt_eq] at hnt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
      rw [← hm] at h0 hord_ge1
      have hm1 : 1 ≤ m := by simpa using hord_ge1
      have hm0 : (m : ℤ) = 0 := by simpa using h0
      have hm_ne0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by linarith : m ≠ 0)
      exact hm_ne0 hm0
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hD_fin.mem_toFinset.mpr hDu0, hu_le⟩,
      by dsimp only [u]; ring⟩
  refine ⟨Z_all, hZ_all_props, hZ_all_mem, fun k => ?_⟩
  have hZ₁_pos : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r ∧ ∀ u ∈ Z₁, ρ₀ < ‖u‖ := by
    by_cases hne : Z₁.Nonempty
    · obtain ⟨u_min, hu_min, hmin_eq⟩ := Finset.exists_mem_eq_inf' hne (fun u => ‖u‖)
      have hpos_min : 0 < ‖u_min‖ := norm_pos_iff.mpr (hZ₁_ne0 u_min hu_min)
      refine ⟨min (r / 2) (‖u_min‖ / 2), by positivity, by linarith [min_le_left (r / 2) (‖u_min‖ / 2)], ?_⟩
      intro u hu
      have hle := Finset.inf'_le (fun v => ‖v‖) hu
      rw [hmin_eq] at hle
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact ⟨r / 2, by positivity, by linarith, fun u hu => (hne ⟨u, hu⟩).elim⟩
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_le, hρ₀_lt⟩ := hZ₁_pos
  have hev_logDeriv : (fun z : ℂ => -deriv g z / g z) =ᶠ[𝓝 0]
      (fun z : ℂ => (∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / (u - z))) + (-deriv L z)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρ₀_pos) fun z hz => ?_
    have hz_norm : ‖z‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz_r : z ∈ Metric.ball 0 r := Metric.ball_subset_ball hρ₀_le hz
    have hz_R' : z ∈ Metric.ball 0 R' := Metric.ball_subset_ball hrR'.le hz_r
    have hz_Z₁ : ∀ u ∈ Z₁, z ≠ u := fun u hu heq => by
      have := hρ₀_lt u hu; rw [← heq] at this; linarith
    have hP_ne0 : P z ≠ 0 := by
      dsimp only [P]; refine Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ ?_
      have hu0 := hZ₁_ne0 u hu; have hzu := hz_Z₁ u hu
      intro h0
      have h0' : (u - z) / u = 0 := by rw [show (u - z) / u = 1 - z / u by field_simp [hu0], h0]
      have huz0 : u - z = 0 := by rw [← div_mul_cancel₀ (u - z) hu0, h0', zero_mul]
      exact hzu (sub_eq_zero.mp huz0).symm
    have hh_ne0 : h z ≠ 0 := hh_nz_r z hz_r
    have hP_d := hasDerivAt_finset_prod_one_sub_div hZ₁_ne0 (fun u => (D u).toNat) hz_Z₁
    have hh_d := (hh_an z hz_R').differentiableAt.hasDerivAt
    have hg_d : HasDerivAt g (deriv P z * h z + P z * deriv h z) z := by
      have hev_g : g =ᶠ[𝓝 z] (fun w => P w * h w) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_R') fun w hw => hg_fac w hw
      exact (hev_g.hasDerivAt_iff).mpr (by
        have hm := hP_d.mul hh_d
        rwa [← hP_d.deriv, ← hh_d.deriv] at hm)
    have hL_d := (hL_deriv z hz_r).deriv
    dsimp only
    rw [hg_d.deriv, hg_fac z hz_R', hP_d.deriv, hL_d]
    have hPz : (∏ u ∈ Z₁, (1 - z / u) ^ (D u).toNat) = P z := rfl
    rw [hPz]
    have hg_ne0 : P z * h z ≠ 0 := mul_ne_zero hP_ne0 hh_ne0
    have hL_term : -(P z * deriv h z) / (P z * h z) = -(deriv h z / h z) := by
      rw [neg_div, mul_div_mul_left _ _ hP_ne0]
    have hP_term_loc :
        -((P z * ∑ u ∈ Z₁, ((D u).toNat : ℂ) * -(1 / (u - z))) * h z) / (P z * h z) =
          ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / (u - z)) := by
      rw [show -((P z * ∑ u ∈ Z₁, ((D u).toNat : ℂ) * -(1 / (u - z))) * h z) =
          (P z * h z) * (-∑ u ∈ Z₁, ((D u).toNat : ℂ) * -(1 / (u - z))) by ring,
        mul_div_cancel_left₀ _ hg_ne0, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    calc -((P z * ∑ u ∈ Z₁, ((D u).toNat : ℂ) * -(1 / (u - z))) * h z + P z * deriv h z) /
          (P z * h z)
        = (-((P z * ∑ u ∈ Z₁, ((D u).toNat : ℂ) * -(1 / (u - z))) * h z) +
            (-(P z * deriv h z))) / (P z * h z) := by rw [neg_add]
      _ = (-((P z * ∑ u ∈ Z₁, ((D u).toNat : ℂ) * -(1 / (u - z))) * h z)) / (P z * h z) +
            (-(P z * deriv h z)) / (P z * h z) := add_div _ _ _
      _ = (∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / (u - z))) + (-(deriv h z / h z)) := by
            rw [hP_term_loc, hL_term]
  have hev_f_g : (fun z => -deriv f (s₀ + z) / f (s₀ + z)) =ᶠ[𝓝 0] (fun z => -deriv g z / g z) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by linarith : 0 < R₁)) fun z hz => ?_
    have hz1 : s₀ + z ∈ Metric.ball s₀ R₁ := by
      simpa [Metric.mem_ball, dist_eq_norm, dist_zero_right] using hz
    have hlin : HasDerivAt (fun w : ℂ => s₀ + w) 1 z :=
      ((hasDerivAt_const z s₀).add (hasDerivAt_id z)).congr_deriv (by simp)
    have hf_d := (hf (s₀ + z) hz1).differentiableAt.hasDerivAt
    have hg_d : deriv g z = deriv f (s₀ + z) := ((hf_d.comp z hlin).congr_deriv (mul_one _)).deriv
    dsimp only; rw [hg_d]
  have hid_k : iteratedDeriv k (fun w => -deriv f w / f w) s₀ =
      iteratedDeriv k (fun z => -deriv g z / g z) 0 := by
    conv_lhs => rw [← add_zero s₀]
    rw [← iteratedDeriv_comp_const_add k (fun w => -deriv f w / f w) s₀ 0]
    exact hev_f_g.iteratedDeriv_eq k
  rw [hid_k, hev_logDeriv.iteratedDeriv_eq k]
  have hP_cd : ContDiffAt ℂ k (fun z => ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / (u - z))) 0 := by
    refine ContDiffAt.sum fun u hu => ContDiffAt.mul contDiffAt_const ?_
    exact (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id)
      (sub_ne_zero.mpr (hZ₁_ne0 u hu)))
  have hL_cd : ContDiffAt ℂ k (fun z => -deriv L z) 0 := by
    have hL_an : AnalyticAt ℂ (fun z => -deriv L z) 0 :=
      (DifferentiableOn.analyticOnNhd hL_diff_r Metric.isOpen_ball 0 (Metric.mem_ball_self hr)).deriv.neg
    exact hL_an.contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_add hP_cd hL_cd, mul_add]
  have hP_term : ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
      iteratedDeriv k (fun z => ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / (u - z))) 0 =
      -∑ ρ ∈ Z_all, ((analyticOrderAt f ρ).toNat : ℂ) * (s₀ - ρ) ^ (-(k + 1 : ℤ)) := by
    have hsum_d : iteratedDeriv k (fun z => ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / (u - z))) 0 =
        ∑ u ∈ Z₁, ((D u).toNat : ℂ) * iteratedDeriv k (fun w : ℂ => (u - w)⁻¹) 0 := by
      have hcd : ∀ u ∈ Z₁, ContDiffAt ℂ k (fun z => ((D u).toNat : ℂ) * (1 / (u - z))) 0 :=
        fun u hu => ContDiffAt.mul contDiffAt_const
          (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.mpr (hZ₁_ne0 u hu)))
      rw [show (fun z => ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (1 / (u - z))) =
          ∑ u ∈ Z₁, fun z => ((D u).toNat : ℂ) * (1 / (u - z)) from by funext z; simp,
        iteratedDeriv_sum hcd]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [one_div]; exact iteratedDeriv_const_mul_field _ _
    rw [hsum_d, Finset.mul_sum]
    have hZ_sum_eq : ∑ ρ ∈ Z_all, ((analyticOrderAt f ρ).toNat : ℂ) * (s₀ - ρ) ^ (-(k + 1 : ℤ)) =
        ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (-u) ^ (-(k + 1 : ℤ)) := by
      dsimp only [Z_all]
      rw [Finset.sum_image (fun a _ b _ hab => by linear_combination hab)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hord_Z₁ u hu, show s₀ - (s₀ + u) = -u by ring]
    rw [hZ_sum_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [iteratedDeriv_inv_sub k u 0 (Ne.symm (hZ₁_ne0 u hu)), sub_zero]
    have hk_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hneg_u : (-u) ^ (-(k + 1 : ℤ)) = (-1 : ℂ) ^ (k + 1) * u ^ (-(k + 1 : ℤ)) := by
      rw [show -u = (-1 : ℂ) * u by ring, mul_zpow, zpow_neg,
        show (k + 1 : ℤ) = ↑(k + 1) from by push_cast; rfl, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [hneg_u]
    calc ((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
          (((D u).toNat : ℂ) * ((Nat.factorial k : ℂ) * u ^ (-(k + 1 : ℤ))))
        = (-1 : ℂ) ^ k * ((Nat.factorial k : ℂ) / (Nat.factorial k : ℂ)) *
            (((D u).toNat : ℂ) * u ^ (-(k + 1 : ℤ))) := by ring
      _ = (-1 : ℂ) ^ k * (((D u).toNat : ℂ) * u ^ (-(k + 1 : ℤ))) := by
            rw [div_self hk_ne, mul_one]
      _ = -(((D u).toNat : ℂ) * ((-1 : ℂ) ^ (k + 1) * u ^ (-(k + 1 : ℤ)))) := by
            rw [pow_succ]; ring
  rw [hP_term, neg_add_cancel_comm]
  have hr_c : 0 < R / 3 := by positivity
  have hrc_r : R / 3 < r := by dsimp only [r]; linarith
  have hdiff_negL_cl : DiffContOnCl ℂ (fun z => -L z) (Metric.ball 0 (R / 3)) :=
    ⟨(hL_diff_r.mono (Metric.ball_subset_ball hrc_r.le)).neg,
     by rw [closure_ball 0 hr_c.ne']
        exact (hL_diff_r.mono (Metric.closedBall_subset_ball hrc_r)).neg.continuousOn⟩
  have hSphere_negL : ∀ z ∈ Metric.sphere (0 : ℂ) (R / 3), ‖-L z‖ ≤ 4 * M_bc := fun z hz => by
    have hz_n : ‖z‖ = R / 3 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz_ball : z ∈ Metric.ball 0 r := by rw [Metric.mem_ball, dist_zero_right, hz_n]; exact hrc_r
    rw [norm_neg]
    calc ‖L z‖ ≤ 2 * M_bc * ‖z‖ / (r - ‖z‖) := hBC_ball z hz_ball
      _ = 4 * M_bc := by rw [hz_n]; dsimp only [r]; field_simp [hR.ne']; ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (k + 1) hr_c
    hdiff_negL_cl hSphere_negL
  have hderiv_id : iteratedDeriv k (fun z => -deriv L z) 0 = iteratedDeriv (k + 1) (fun z => -L z) 0 := by
    have h1 : deriv (fun z => -L z) =ᶠ[𝓝 0] (fun z => -deriv L z) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun z hz =>
        (hL_deriv z hz).neg.deriv.trans (congrArg Neg.neg (hL_deriv z hz).deriv).symm
    rw [iteratedDeriv_succ']
    exact (h1.iteratedDeriv_eq k).symm
  rw [hderiv_id, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
    one_div]
  calc (Nat.factorial k : ℝ)⁻¹ * ‖iteratedDeriv (k + 1) (fun z => -L z) 0‖
      ≤ (Nat.factorial k : ℝ)⁻¹ * ((Nat.factorial (k + 1) : ℝ) * (4 * M_bc) / (R / 3) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hcauchy (by positivity)
    _ = (k + 1 : ℝ) * (4 * M_bc) / (R / 3 : ℝ) ^ (k + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hfk]

/-- Specialization of `borel_caratheodory_peeled_iteratedDeriv_decomp` to
    `DirichletCharacter.LFunction ψ` at `s₀ = (1 + δ) + I * y` (`0 < δ ≤ 1 / 30`, `N ≥ 2`, `ψ ≠ 1`),
    with `R = 5 / 6`, `400 * L` full-disk multiplicity cap, and unconditional Cauchy error bound. -/
public theorem dirichletL_peeled_iteratedDeriv_decomp {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 30)
    (y : ℝ) :
    ∃ Z_all : Finset ℂ,
      (∀ ρ ∈ Z_all, ρ ∈ Metric.closedBall ((1 + δ : ℂ) + Complex.I * y) (5 / 12 : ℝ) ∧
        DirichletCharacter.LFunction ψ ρ = 0 ∧
        1 ≤ (analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat) ∧
      (∀ ρ ∈ Metric.closedBall ((1 + δ : ℂ) + Complex.I * y) (5 / 12 : ℝ),
        DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_all) ∧
      (∑ ρ ∈ Z_all, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤
        400 * Real.log ((N : ℝ) * (|y| + 3))) ∧
      ∀ k : ℕ,
        ‖((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
            iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
              DirichletCharacter.LFunction ψ w) ((1 + δ : ℂ) + Complex.I * y) +
          ∑ ρ ∈ Z_all, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
            (((1 + δ : ℂ) + Complex.I * y) - ρ) ^ (-(k + 1 : ℤ))‖ ≤
            (k + 1 : ℝ) * (30 * Real.log ((N : ℝ) * (|y| + 3)) +
              4 * max 0 (Real.log (1 / (18 * δ * Real.log ((N : ℝ) * (|y| + 3)))))) *
              (18 / 5 : ℝ) ^ (k + 1) := by
  set L : ℝ := Real.log ((N : ℝ) * (|y| + 3))
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hL_gt : (5 / 3 : ℝ) < L :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg y]))
  have hL_pos : 0 < L := by linarith
  set s₀ : ℂ := ((1 + δ : ℝ) : ℂ) + Complex.I * (y : ℂ)
  have hs₀_eq : ((1 + δ : ℂ) + Complex.I * y) = s₀ := by dsimp only [s₀]; push_cast; rfl
  have hs₀_re : s₀.re = 1 + δ := by simp [s₀]
  set M : ℝ := 6 * (N : ℝ) * (|y| + 3)
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) (Metric.ball s₀ (11 / 12)) :=
    (LFunction_analyticOnNhd_univ hψ).mono (Set.subset_univ _)
  have hf0 : DirichletCharacter.LFunction ψ s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by linarith)
  have hM : ∀ z ∈ Metric.closedBall s₀ (5 / 6), ‖DirichletCharacter.LFunction ψ z‖ ≤ M := fun z hz => by
    have hcb : ‖z - s₀‖ ≤ 5 / 6 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hcb)).1
    simp only [Complex.sub_re, hs₀_re] at hre
    have hs₀_n : ‖s₀‖ ≤ 1 + δ + |y| := by
      calc ‖s₀‖ ≤ ‖((1 + δ : ℝ) : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
        _ = 1 + δ + |y| := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hz_n : ‖z‖ ≤ |y| + 3 := calc
      ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
      _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
      _ ≤ 5 / 6 + (1 + δ + |y|) := add_le_add hcb hs₀_n
      _ ≤ |y| + 3 := by linarith
    calc ‖DirichletCharacter.LFunction ψ z‖
        ≤ (N : ℝ) * ‖z‖ / z.re := LFunction_norm_le_of_re_pos hψ (by linarith)
      _ ≤ (N : ℝ) * (|y| + 3) / (1 / 6) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz_n (by positivity))
            (by norm_num) (by linarith)
      _ = M := by dsimp only [M]; ring
  obtain ⟨Z_all, hZ_props, hZ_mem, hZ_bound⟩ :=
    borel_caratheodory_peeled_iteratedDeriv_decomp (R := 5 / 6) (R₁ := 11 / 12) (M := M)
      (by norm_num) (by norm_num) hf hf0 hM
  have hZ_cb : ∀ ρ ∈ Z_all, ρ ∈ Metric.closedBall ((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y) (11 / 24 : ℝ) ∧
      DirichletCharacter.LFunction ψ ρ = 0 := fun ρ hρ => by
    obtain ⟨hρ_cb, hρ0, _⟩ := hZ_props ρ hρ
    rw [Metric.mem_closedBall, dist_eq_norm, show (5 / 6 : ℝ) / 2 = 5 / 12 by norm_num] at hρ_cb
    refine ⟨?_, hρ0⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖ρ - ((1 + (1 / 30 : ℝ) : ℂ) + Complex.I * y)‖
        = ‖(ρ - s₀) - (((1 / 30 - δ : ℝ) : ℂ))‖ := by dsimp only [s₀]; push_cast; ring
      _ ≤ ‖ρ - s₀‖ + ‖((1 / 30 - δ : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 5 / 12 + (1 / 30 - δ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; gcongr
      _ ≤ 11 / 24 := by linarith
  have hfull := dirichletL_bc_full_disk_zero_density hN2 hψ y Z_all
    (fun ρ hρ => by simpa [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div] using hZ_cb ρ hρ)
  have hbc_log : Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖) ≤
      (15 / 2 : ℝ) * L + max 0 (Real.log (1 / (18 * δ * L))) := by
    have hlow : δ / (31 / 30 : ℝ) ≤ ‖DirichletCharacter.LFunction ψ s₀‖ := by
      have hge := LFunction_norm_ge_of_one_lt_re ψ (by linarith : 1 < s₀.re)
      rw [hs₀_re, add_sub_cancel_left] at hge
      exact (div_le_div_of_nonneg_left hδ_pos.le (by linarith) (by linarith)).trans hge
    have hr1 : 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ ≤
        (2 ^ 10 * ((N : ℝ) * (|y| + 3) * L)) * (1 / (18 * δ * L)) := by
      have h1 : 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ ≤ 2 * M / (δ / (31 / 30 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
      have h2 : 2 * M / (δ / (31 / 30 : ℝ)) =
          (2 * 6 * (31 / 30 : ℝ) * 18 * ((N : ℝ) * (|y| + 3) * L)) * (1 / (18 * δ * L)) := by
        dsimp only [M]; field_simp [hδ_pos.ne', hL_pos.ne']
      rw [h2] at h1
      calc 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖
          ≤ (2 * 6 * (31 / 30 : ℝ) * 18 * ((N : ℝ) * (|y| + 3) * L)) * (1 / (18 * δ * L)) := h1
        _ ≤ (2 ^ 10 * ((N : ℝ) * (|y| + 3) * L)) * (1 / (18 * δ * L)) := by
            gcongr; nlinarith [show 0 ≤ (N : ℝ) * (|y| + 3) * L by positivity]
    have h2M_pos : 0 < 2 * M / ‖DirichletCharacter.LFunction ψ s₀‖ :=
      div_pos (by positivity) (norm_pos_iff.mpr hf0)
    have harg_pos : 0 < (N : ℝ) * (|y| + 3) := by positivity
    calc Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖)
        ≤ Real.log ((2 ^ 10 * ((N : ℝ) * (|y| + 3) * L)) * (1 / (18 * δ * L))) :=
          Real.log_le_log h2M_pos hr1
      _ = 10 * Real.log 2 + L + Real.log L + Real.log (1 / (18 * δ * L)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_mul harg_pos.ne' hL_pos.ne', Real.log_pow, Nat.cast_ofNat]
          ring
      _ ≤ 10 * (7 / 10 : ℝ) + L + L / 2 + max 0 (Real.log (1 / (18 * δ * L))) := by
          gcongr
          · exact log_two_lt_seven_tenths.le
          · linarith [two_mul_log_le_self hL_pos]
          · exact le_max_right _ _
      _ ≤ (15 / 2 : ℝ) * L + max 0 (Real.log (1 / (18 * δ * L))) := by linarith
  refine ⟨Z_all, fun ρ hρ => by
      have := hZ_props ρ hρ
      rw [show (5 / 6 : ℝ) / 2 = 5 / 12 by norm_num] at this
      rwa [hs₀_eq],
    fun ρ hρ_cb hρ0 => by
      rw [hs₀_eq] at hρ_cb
      rw [show (5 / 6 : ℝ) / 2 = 5 / 12 by norm_num] at hZ_mem
      exact hZ_mem ρ hρ_cb hρ0,
    hfull, fun k => ?_⟩
  have hk := hZ_bound k
  rw [hs₀_eq]
  have h518 : (1 : ℝ) / ((5 / 6 : ℝ) / 3) ^ (k + 1) = (18 / 5 : ℝ) ^ (k + 1) := by
    rw [← one_div_pow]; congr 1; norm_num
  calc ‖((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
          iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
            DirichletCharacter.LFunction ψ w) s₀ +
        ∑ ρ ∈ Z_all, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
          (s₀ - ρ) ^ (-(k + 1 : ℤ))‖
      ≤ (k + 1 : ℝ) * (4 * Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖)) /
          ((5 / 6 : ℝ) / 3) ^ (k + 1) := hk
    _ = (k + 1 : ℝ) * (4 * Real.log (2 * M / ‖DirichletCharacter.LFunction ψ s₀‖)) *
          (18 / 5 : ℝ) ^ (k + 1) := by rw [div_eq_mul_one_div, ← mul_assoc, h518]
    _ ≤ (k + 1 : ℝ) * (30 * L + 4 * max 0 (Real.log (1 / (18 * δ * L)))) *
          (18 / 5 : ℝ) ^ (k + 1) := by gcongr; linarith

#print axioms borel_caratheodory_peeled_iteratedDeriv_decomp
#print axioms dirichletL_peeled_iteratedDeriv_decomp

end
end ExactFlickerTheorem.RiemannHypothesis.Research.BorelDensityAndCauchyDerivativeEngine
