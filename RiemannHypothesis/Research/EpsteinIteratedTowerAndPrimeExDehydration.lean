module

public import RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge
public import ExactSpecies.PrimeEX.DehydratingPrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinZeroSlackContractDischarge

@[expose] public section

/-!
# `GRH42.2–42.3` — Iterated Zero-Slack Tower `M_D^{(2K)}` & PrimeEX Square-Dehydration (`#023`)

Upgrades the unconditionally discharged `GRH42.1` Epstein zero-slack framework along both axes
validated by `probe_grh42_epstein_md_tower_and_primeex_dehydration.py`:
1. **Double-Integrated `M_D^{(2)}` & All-Order Even Tower `M_D^{(2K+2)}` (`GRH42.2`):**
   Recursively integrates `M_D^{(k+1)}(v) = ∫_{u ∈ (0, v]} M_D^{(k)}(u) / u du`, proves exact
   self-preserving exponential regularity (`|M_D^{(k+1)}(e^{-x})| ≤ 2^k K e^{-x/2}`), establishes
   the exact all-order zero-slack identity
     `w_D (√D/(2π))^σ Γ(σ) (-ζ(σ)).re L(χ, σ).re = 2 ∑_{j=0}^K α^{2j} M_D^{(2j+1)}(1)
       + 2 α^{2(K+1)} ∫_{u ∈ (0,1]} cosh(α log(1/u)) M_D^{(2K+2)}(u) / u du` (`α = σ - 1/2`),
   and delivers the strictly stronger `M_D^{(2)}` & `M_D^{(2K+2)}` Siegel-zero positivity gates
   (clearing real dipping champions such as `D = 77,683` and `D = 85,507` where `M_D^{(1)} < 0`
   while `M_D^{(2)} ≥ +8.76 > 0`).
2. **PrimeEX Square-Dehydration Wired to `#023` `DehydratingPrimeEx` (`GRH42.3`):**
   Defines `primeExSquareDehydratedEpsteinSum S χZ n = ∑_{T ⊆ S, d_T^2 ∣ n} (-1)^|T| r_D(n / d_T^2)`,
   proves its inductive insertion recurrence, multiplicativity, global nonnegativity `0 ≤ r_D^{[S]}(n)`,
   **100% inert-square & inert-multiple annihilation** (`r_D^{[S]}(n) = 0` whenever an inert prime
   `p ∈ S` divides `n`), direct `#023` `primeSupportFinset`/`dehydrateNat` extinction, the exact
   `primeExDehydratedMD` series identity with leading Euler factor `∏_{p ∈ S} (1 - p^{-2})`, and
   the strictly positive PrimeEX-weighted zero-slack Siegel gate.
-/

-- ============================================================================
-- SECTION 1 (`GRH42.2`): ITERATED LOG-INTEGRAL TOWER `M_D^{(2K)}` & ZERO-SLACK GATE
-- ============================================================================

/-- Single log-integral step `(I F)(v) = ∫_{u ∈ (0, v]} F(u) / u du`. -/
noncomputable def logIterIntegralStep (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ u in Set.Ioc (0 : ℝ) v, F u / u

/-- `k`-fold iterated log-integral tower (`k = 0` gives `F`, `k = 1` gives `I F`, ...). -/
noncomputable def logIterIntegral : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, F => F
  | k + 1, F => logIterIntegralStep (logIterIntegral k F)

/-- Double-integrated ExactFlicker kernel `M_D^{(2)}(v) = ∫_{u ∈ (0, v]} M_D(u) / u du`. -/
noncomputable def exactFlickerMD2 (D : ℕ) (h wD : ℝ) (χZ : ℤ → ℤ) (v : ℝ) : ℝ :=
  logIterIntegralStep (exactFlickerMD D h wD χZ) v

/-- Iterated ExactFlicker tower `M_D^{(k+1)}` (`k = 0 ↦ M_D^{(1)}`, `k = 1 ↦ M_D^{(2)}`, ...). -/
noncomputable def exactFlickerMDTower (k : ℕ) (D : ℕ) (h wD : ℝ) (χZ : ℤ → ℤ) : ℝ → ℝ :=
  logIterIntegral k (exactFlickerMD D h wD χZ)

/-- Regularity invariant in exponential coordinates `x = log(1/u)` preserved by `logIterIntegralStep`. -/
structure ExpHalfDecayReg (F : ℝ → ℝ) : Prop where
  hcont : Continuous (fun x : ℝ => F (Real.exp (-x)))
  hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → |F (Real.exp (-x))| ≤ K * Real.exp (-(x / 2))

private theorem expHalfDecayReg_integrableOn_Ioi {F : ℝ → ℝ} (hF : ExpHalfDecayReg F) (a : ℝ) :
    IntegrableOn (fun t : ℝ => F (Real.exp (-t))) (Set.Ioi a) := by
  obtain ⟨K, hK, hKb⟩ := hF.hbound
  have hIoi0 : IntegrableOn (fun t : ℝ => F (Real.exp (-t))) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => K * Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul K
    refine hdom.mono' hF.hcont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [Real.norm_eq_abs, show -(1 / 2 : ℝ) * t = -(t / 2) by ring]
    exact hKb t (Set.mem_Ioi.mp ht).le
  rcases le_total 0 a with ha0 | ha0
  · exact hIoi0.mono_set (Set.Ioi_subset_Ioi ha0)
  · have hIoc : IntegrableOn (fun t : ℝ => F (Real.exp (-t))) (Set.Ioc a 0) :=
      hF.hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← Set.Ioc_union_Ioi_eq_Ioi ha0]
    exact hIoc.union hIoi0

private theorem logIterIntegralStep_exp_eq_and_reg {F : ℝ → ℝ} (hF : ExpHalfDecayReg F) :
    (∀ x : ℝ, logIterIntegralStep F (Real.exp (-x)) = ∫ t in Set.Ioi x, F (Real.exp (-t))) ∧
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => logIterIntegralStep F (Real.exp (-t))) (-F (Real.exp (-x))) x) ∧
    ExpHalfDecayReg (logIterIntegralStep F) := by
  have hIoi_eq : ∀ x : ℝ, logIterIntegralStep F (Real.exp (-x)) = ∫ t in Set.Ioi x, F (Real.exp (-t)) := fun x => by
    unfold logIterIntegralStep
    have himg : (fun t : ℝ => Real.exp (-t)) '' Set.Ioi x = Set.Ioo (0 : ℝ) (Real.exp (-x)) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by linarith)⟩
      · rintro ⟨hu0, hu1⟩
        refine ⟨-Real.log u, ?_, by rw [neg_neg, Real.exp_log hu0]⟩
        have h1 := Real.log_lt_log hu0 hu1; rw [Real.log_exp] at h1; linarith
    have hderiv_e : ∀ t ∈ Set.Ioi x, HasDerivWithinAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) (Set.Ioi x) t :=
      fun t _ => ((hasDerivAt_neg t).exp.congr_deriv (by ring)).hasDerivWithinAt
    have hinj_e : Set.InjOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi x) :=
      fun t₁ _ t₂ _ ht => by linarith [Real.exp_injective ht]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← himg,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_e hinj_e]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => logIterIntegralStep F (Real.exp (-t))) (-F (Real.exp (-x))) x := fun x => by
    rw [show (fun t : ℝ => logIterIntegralStep F (Real.exp (-t))) = fun t : ℝ => ∫ s in Set.Ioi t, F (Real.exp (-s)) from
      funext hIoi_eq]
    have hsplit : ∀ t : ℝ, (∫ s in Set.Ioi t, F (Real.exp (-s))) =
        (∫ s in Set.Ioi x, F (Real.exp (-s))) - ∫ s in x..t, F (Real.exp (-s)) := fun t => by
      rcases le_total x t with hxt | htx
      · have h1 : (∫ s in Set.Ioc x t, F (Real.exp (-s))) + (∫ s in Set.Ioi t, F (Real.exp (-s))) =
            ∫ s in Set.Ioi x, F (Real.exp (-s)) := by
          rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hF.hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (expHalfDecayReg_integrableOn_Ioi hF t), Set.Ioc_union_Ioi_eq_Ioi hxt]
        rw [intervalIntegral.integral_of_le hxt]; linarith
      · have h1 : (∫ s in Set.Ioc t x, F (Real.exp (-s))) + (∫ s in Set.Ioi x, F (Real.exp (-s))) =
            ∫ s in Set.Ioi t, F (Real.exp (-s)) := by
          rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hF.hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (expHalfDecayReg_integrableOn_Ioi hF x), Set.Ioc_union_Ioi_eq_Ioi htx]
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htx]; linarith
    rw [show (fun t : ℝ => ∫ s in Set.Ioi t, F (Real.exp (-s))) =
        fun t : ℝ => (∫ s in Set.Ioi x, F (Real.exp (-s))) - ∫ s in x..t, F (Real.exp (-s)) from funext hsplit]
    have hd_int : HasDerivAt (fun t : ℝ => ∫ s in x..t, F (Real.exp (-s))) (F (Real.exp (-x))) x :=
      intervalIntegral.integral_hasDerivAt_right (hF.hcont.intervalIntegrable x x)
        (hF.hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hF.hcont.continuousAt
    exact ((hasDerivAt_const x _).sub hd_int).congr_deriv (by ring)
  obtain ⟨K, hK, hKb⟩ := hF.hbound
  have hreg : ExpHalfDecayReg (logIterIntegralStep F) := by
    refine ⟨continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt, ⟨2 * K, by positivity, fun x hx => ?_⟩⟩
    rw [hIoi_eq x]
    have hnorm := MeasureTheory.norm_integral_le_integral_norm (f := fun t : ℝ => F (Real.exp (-t)))
      (μ := volume.restrict (Set.Ioi x))
    rw [Real.norm_eq_abs] at hnorm
    have hdom : IntegrableOn (fun t : ℝ => K * Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi x) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) x).const_mul K
    have hle : (∫ t in Set.Ioi x, ‖F (Real.exp (-t))‖) ≤ ∫ t in Set.Ioi x, K * Real.exp (-(1 / 2 : ℝ) * t) := by
      refine setIntegral_mono_on (expHalfDecayReg_integrableOn_Ioi hF x).norm hdom measurableSet_Ioi fun t ht => ?_
      rw [Real.norm_eq_abs, show -(1 / 2 : ℝ) * t = -(t / 2) by ring]
      exact hKb t (le_trans hx (Set.mem_Ioi.mp ht).le)
    have heval : (∫ t in Set.Ioi x, K * Real.exp (-(1 / 2 : ℝ) * t)) = 2 * K * Real.exp (-(x / 2)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) x]
      have : -(1 / 2 : ℝ) * x = -(x / 2) := by ring
      rw [this]; ring
    linarith
  exact ⟨hIoi_eq, hderiv, hreg⟩

private theorem logIterIntegral_reg (k : ℕ) {F : ℝ → ℝ} (hF : ExpHalfDecayReg F) :
    ExpHalfDecayReg (logIterIntegral k F) := by
  induction k with
  | zero => exact hF
  | succ k ih => exact (logIterIntegralStep_exp_eq_and_reg ih).2.2

private theorem ibp_sinh_and_cosh_step {F : ℝ → ℝ} (hF : ExpHalfDecayReg F)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 1 / 2) :
    IntegrableOn (fun x : ℝ => Real.sinh (α * x) * F (Real.exp (-x))) (Set.Ioi 0) ∧
    IntegrableOn (fun x : ℝ => Real.cosh (α * x) * F (Real.exp (-x))) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.sinh (α * x) * F (Real.exp (-x))) =
      α * ∫ x in Set.Ioi (0 : ℝ), Real.cosh (α * x) * logIterIntegralStep F (Real.exp (-x)) ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.cosh (α * x) * F (Real.exp (-x))) =
      logIterIntegralStep F 1 +
        α * ∫ x in Set.Ioi (0 : ℝ), Real.sinh (α * x) * logIterIntegralStep F (Real.exp (-x)) := by
  have hstep := logIterIntegralStep_exp_eq_and_reg hF
  have hG := hstep.2.2
  have htrig_int : ∀ {H : ℝ → ℝ}, ExpHalfDecayReg H →
      IntegrableOn (fun x : ℝ => Real.sinh (α * x) * H (Real.exp (-x))) (Set.Ioi 0) ∧
      IntegrableOn (fun x : ℝ => Real.cosh (α * x) * H (Real.exp (-x))) (Set.Ioi 0) := fun {H} hH => by
    obtain ⟨K, hK, hKb⟩ := hH.hbound
    have hdom : IntegrableOn (fun x : ℝ => K * Real.exp (-(1 / 2 - α) * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(1 / 2 - α) < 0) 0).const_mul K
    refine ⟨hdom.mono' ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).mul hH.hcont).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_),
      hdom.mono' ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul hH.hcont).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_)⟩
    · have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      rw [Real.norm_eq_abs, abs_mul]
      have hsh : |Real.sinh (α * x)| ≤ Real.exp (α * x) := by
        rw [Real.sinh_eq, abs_le]; have := Real.exp_le_exp.mpr (show -(α * x) ≤ α * x by nlinarith)
        constructor <;> linarith [Real.exp_pos (α * x), Real.exp_pos (-(α * x))]
      calc |Real.sinh (α * x)| * |H (Real.exp (-x))|
          ≤ Real.exp (α * x) * (K * Real.exp (-(x / 2))) := mul_le_mul hsh (hKb x hx0) (abs_nonneg _) (Real.exp_pos _).le
        _ = K * Real.exp (-(1 / 2 - α) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    · have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _)]
      have hch : Real.cosh (α * x) ≤ Real.exp (α * x) := by
        rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -(α * x) ≤ α * x by nlinarith)]
      calc Real.cosh (α * x) * |H (Real.exp (-x))|
          ≤ Real.exp (α * x) * (K * Real.exp (-(x / 2))) := mul_le_mul hch (hKb x hx0) (abs_nonneg _) (Real.exp_pos _).le
        _ = K * Real.exp (-(1 / 2 - α) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  obtain ⟨hFs, hFc⟩ := htrig_int hF
  obtain ⟨hGs, hGc⟩ := htrig_int hG
  obtain ⟨Kg, hKg, hKgb⟩ := hG.hbound
  have hdec : Tendsto (fun x : ℝ => Kg * Real.exp (-(1 / 2 - α) * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -(1 / 2 - α) * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul Kg
  -- IBP 1: `sinh` -> `cosh` via `K(x) = -sinh(α x) * G(exp(-x))`
  have hsinh_eq : (∫ x in Set.Ioi (0 : ℝ), Real.sinh (α * x) * F (Real.exp (-x))) =
      α * ∫ x in Set.Ioi (0 : ℝ), Real.cosh (α * x) * logIterIntegralStep F (Real.exp (-x)) := by
    let Kfn : ℝ → ℝ := fun x => -Real.sinh (α * x) * logIterIntegralStep F (Real.exp (-x))
    have hKd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt Kfn
        (Real.sinh (α * x) * F (Real.exp (-x)) - α * (Real.cosh (α * x) * logIterIntegralStep F (Real.exp (-x)))) x := fun x _ => by
      have hsh : HasDerivAt (fun t => -Real.sinh (α * t)) (-(Real.cosh (α * x) * α)) x :=
        ((Real.hasDerivAt_sinh (α * x)).comp x (by simpa using (hasDerivAt_id x).const_mul α)).neg
      exact (hsh.mul (hstep.2.1 x)).congr_deriv (by ring)
    have hKlim : Tendsto Kfn atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hdec
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      dsimp only [Kfn]; rw [Real.norm_eq_abs, abs_mul, abs_neg]
      have hsh : |Real.sinh (α * x)| ≤ Real.exp (α * x) := by
        rw [Real.sinh_eq, abs_le]; have := Real.exp_le_exp.mpr (show -(α * x) ≤ α * x by nlinarith)
        constructor <;> linarith [Real.exp_pos (α * x), Real.exp_pos (-(α * x))]
      calc |Real.sinh (α * x)| * |logIterIntegralStep F (Real.exp (-x))|
          ≤ Real.exp (α * x) * (Kg * Real.exp (-(x / 2))) := mul_le_mul hsh (hKgb x hx) (abs_nonneg _) (Real.exp_pos _).le
        _ = Kg * Real.exp (-(1 / 2 - α) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hKd (hFs.sub (hGc.const_mul α)) hKlim
    have hK0 : Kfn 0 = 0 := by dsimp only [Kfn]; simp
    rw [hK0, sub_zero, integral_sub hFs (hGc.const_mul α), integral_const_mul] at hftc
    linarith
  -- IBP 2: `cosh` -> `sinh` via `L(x) = -cosh(α x) * G(exp(-x))`
  have hcosh_eq : (∫ x in Set.Ioi (0 : ℝ), Real.cosh (α * x) * F (Real.exp (-x))) =
      logIterIntegralStep F 1 +
        α * ∫ x in Set.Ioi (0 : ℝ), Real.sinh (α * x) * logIterIntegralStep F (Real.exp (-x)) := by
    let Lfn : ℝ → ℝ := fun x => -Real.cosh (α * x) * logIterIntegralStep F (Real.exp (-x))
    have hLd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt Lfn
        (Real.cosh (α * x) * F (Real.exp (-x)) - α * (Real.sinh (α * x) * logIterIntegralStep F (Real.exp (-x)))) x := fun x _ => by
      have hch : HasDerivAt (fun t => -Real.cosh (α * t)) (-(Real.sinh (α * x) * α)) x :=
        ((Real.hasDerivAt_cosh (α * x)).comp x (by simpa using (hasDerivAt_id x).const_mul α)).neg
      exact (hch.mul (hstep.2.1 x)).congr_deriv (by ring)
    have hLlim : Tendsto Lfn atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hdec
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      dsimp only [Lfn]; rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.cosh_pos _)]
      have hch : Real.cosh (α * x) ≤ Real.exp (α * x) := by
        rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -(α * x) ≤ α * x by nlinarith)]
      calc Real.cosh (α * x) * |logIterIntegralStep F (Real.exp (-x))|
          ≤ Real.exp (α * x) * (Kg * Real.exp (-(x / 2))) := mul_le_mul hch (hKgb x hx) (abs_nonneg _) (Real.exp_pos _).le
        _ = Kg * Real.exp (-(1 / 2 - α) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hLd (hFc.sub (hGs.const_mul α)) hLlim
    have hL0 : Lfn 0 = -logIterIntegralStep F 1 := by dsimp only [Lfn]; simp
    rw [hL0, zero_sub, neg_neg, integral_sub hFc (hGs.const_mul α), integral_const_mul] at hftc
    linarith
  exact ⟨hFs, hFc, hsinh_eq, hcosh_eq⟩

private theorem cov_Ioc_to_Ioi_cosh_sinh {H : ℝ → ℝ} (hH : ExpHalfDecayReg H)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 1 / 2) :
    (∫ u in Set.Ioc (0 : ℝ) 1, Real.sinh (α * Real.log (1 / u)) * H u / u) =
      ∫ x in Set.Ioi (0 : ℝ), Real.sinh (α * x) * H (Real.exp (-x)) ∧
    IntegrableOn (fun u : ℝ => Real.cosh (α * Real.log (1 / u)) * H u / u) (Set.Ioc 0 1) ∧
    (∫ u in Set.Ioc (0 : ℝ) 1, Real.cosh (α * Real.log (1 / u)) * H u / u) =
      ∫ x in Set.Ioi (0 : ℝ), Real.cosh (α * x) * H (Real.exp (-x)) := by
  have himg : (fun x : ℝ => Real.exp (-x)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    · rintro ⟨hu0, hu1⟩; exact ⟨-Real.log u, by linarith [Real.log_neg hu0 hu1], by rw [neg_neg, Real.exp_log hu0]⟩
  have hderiv_e : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) (Set.Ioi 0) x :=
    fun x _ => ((hasDerivAt_neg x).exp.congr_deriv (by ring)).hasDerivWithinAt
  have hinj_e : Set.InjOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) :=
    fun x _ y _ hxy => by linarith [Real.exp_injective hxy]
  have hstep := ibp_sinh_and_cosh_step hH hα_nn hα_lt
  have hpull_s : (fun x : ℝ => |-Real.exp (-x)| •
      (Real.sinh (α * Real.log (1 / Real.exp (-x))) * H (Real.exp (-x)) / Real.exp (-x))) =
      fun x : ℝ => Real.sinh (α * x) * H (Real.exp (-x)) := by
    ext x; rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, one_div, ← Real.exp_neg, neg_neg,
      Real.log_exp, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hpull_c : (fun x : ℝ => |-Real.exp (-x)| •
      (Real.cosh (α * Real.log (1 / Real.exp (-x))) * H (Real.exp (-x)) / Real.exp (-x))) =
      fun x : ℝ => Real.cosh (α * x) * H (Real.exp (-x)) := by
    ext x; rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, one_div, ← Real.exp_neg, neg_neg,
      Real.log_exp, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hc_int_Ioo : IntegrableOn (fun u : ℝ => Real.cosh (α * Real.log (1 / u)) * H u / u) (Set.Ioo 0 1) := by
    rw [← himg]
    exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv_e hinj_e (g := fun u : ℝ => Real.cosh (α * Real.log (1 / u)) * H u / u)).mpr
      (by rw [hpull_c]; exact hstep.2.1)
  refine ⟨?_, (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hc_int_Ioo, ?_⟩
  · rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← himg,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_e hinj_e, hpull_s]
  · rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← himg,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_e hinj_e, hpull_c]

/-- **`GRH42.2a` (All-Order Iterated `M_D^{(2K+2)}` Zero-Slack Representation):**
    For EVERY odd real primitive `(D, χ, χZ)`, `wD > 0`, `σ ∈ [1/2, 1)` (`α = σ - 1/2`),
    and EVERY tower depth `K : ℕ` (`K = 0` is the exact `M_D^{(2)}` identity!): -/
theorem epstein_MD_even_tower_zero_slack_identity {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (hwD : 0 < wD)
    {σ : ℝ} (hσ_lo : (1 / 2 : ℝ) ≤ σ) (hσ_lt : σ < 1) (K : ℕ) :
    let h_D := epsteinClassNumberH D wD χZ
    let α := σ - 1 / 2
    IntegrableOn (fun u : ℝ => Real.cosh (α * Real.log (1 / u)) *
      exactFlickerMDTower (2 * K + 1) D h_D wD χZ u / u) (Set.Ioc 0 1) ∧
    wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re *
        (DirichletCharacter.LFunction χ (σ : ℂ)).re =
      2 * (∑ j ∈ Finset.range (K + 1), α ^ (2 * j) * exactFlickerMDTower (2 * j) D h_D wD χZ 1) +
        2 * α ^ (2 * (K + 1)) *
          ∫ u in Set.Ioc (0 : ℝ) 1, Real.cosh (α * Real.log (1 / u)) *
            exactFlickerMDTower (2 * K + 1) D h_D wD χZ u / u := by
  intro h_D α
  have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
  have hα_lt : α < 1 / 2 := by dsimp only [α]; linarith
  have hprops := isRealCharLift_props hD2 hlift
  have hbase_bd := exactFlickerMD_eq_Ioi_integral_and_bound hD2 hprops.2.1 hprops.2.2.1 h_D wD
  have hF0 : ExpHalfDecayReg (exactFlickerMD D h_D wD χZ) :=
    ⟨continuous_iff_continuousAt.mpr fun x => (hbase_bd.2.1 x).continuousAt, hbase_bd.2.2⟩
  have hhc := (epsteinThetaZeroSlackContract_unconditional_discharge hD2 hprim hodd hinv hroot hlift hwD).1 σ hσ_lo hσ_lt
  -- Prove the inductive `Ioi 0` expansion first, then pull back to `Ioc 0 1`
  have hind : ∀ m : ℕ,
      wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re *
          (DirichletCharacter.LFunction χ (σ : ℂ)).re =
        2 * (∑ j ∈ Finset.range (m + 1), α ^ (2 * j) * exactFlickerMDTower (2 * j) D h_D wD χZ 1) +
          2 * α ^ (2 * (m + 1)) *
            ∫ x in Set.Ioi (0 : ℝ), Real.cosh (α * x) *
              exactFlickerMDTower (2 * m + 1) D h_D wD χZ (Real.exp (-x)) := by
    intro m
    induction m with
    | zero =>
      have hcov0 := cov_Ioc_to_Ioi_cosh_sinh hF0 hα_nn hα_lt
      have hstep0 := ibp_sinh_and_cosh_step hF0 hα_nn hα_lt
      rw [hhc.h_int_eq, hcov0.1, hstep0.2.2.1]
      simp only [Finset.sum_range_one, pow_zero, one_mul, exactFlickerMDTower, logIterIntegral, mul_zero, zero_add]
      ring
    | succ m ih =>
      have hreg1 : ExpHalfDecayReg (exactFlickerMDTower (2 * m + 1) D h_D wD χZ) :=
        logIterIntegral_reg (2 * m + 1) hF0
      have hreg2 : ExpHalfDecayReg (exactFlickerMDTower (2 * m + 2) D h_D wD χZ) :=
        logIterIntegral_reg (2 * m + 2) hF0
      have hstep1 := (ibp_sinh_and_cosh_step hreg1 hα_nn hα_lt).2.2.2
      have hstep2 := (ibp_sinh_and_cosh_step hreg2 hα_nn hα_lt).2.2.1
      change (∫ x in Set.Ioi (0 : ℝ), Real.cosh (α * x) * exactFlickerMDTower (2 * m + 1) D h_D wD χZ (Real.exp (-x))) =
        exactFlickerMDTower (2 * m + 2) D h_D wD χZ 1 +
          α * ∫ x in Set.Ioi (0 : ℝ), Real.sinh (α * x) * exactFlickerMDTower (2 * m + 2) D h_D wD χZ (Real.exp (-x))
        at hstep1
      change (∫ x in Set.Ioi (0 : ℝ), Real.sinh (α * x) * exactFlickerMDTower (2 * m + 2) D h_D wD χZ (Real.exp (-x))) =
        α * ∫ x in Set.Ioi (0 : ℝ), Real.cosh (α * x) * exactFlickerMDTower (2 * m + 3) D h_D wD χZ (Real.exp (-x))
        at hstep2
      have hsum_succ : (∑ j ∈ Finset.range (m + 1 + 1), α ^ (2 * j) * exactFlickerMDTower (2 * j) D h_D wD χZ 1) =
          (∑ j ∈ Finset.range (m + 1), α ^ (2 * j) * exactFlickerMDTower (2 * j) D h_D wD χZ 1) +
            α ^ (2 * (m + 1)) * exactFlickerMDTower (2 * (m + 1)) D h_D wD χZ 1 := Finset.sum_range_succ _ (m + 1)
      have hidx1 : 2 * (m + 1) = 2 * m + 2 := by ring
      have hidx2 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      have hidx3 : 2 * (m + 1 + 1) = 2 * m + 4 := by ring
      rw [ih, hstep1, hstep2, hsum_succ, hidx2, hidx3, hidx1]
      ring
  have hcovK := cov_Ioc_to_Ioi_cosh_sinh (logIterIntegral_reg (2 * K + 1) hF0) hα_nn hα_lt
  exact ⟨hcovK.2.1, (hind K).trans (by dsimp only [exactFlickerMDTower]; rw [hcovK.2.2])⟩

/-- **`GRH42.2b` (Upgraded Strictly-Stronger `M_D^{(2)}` & All-Order `M_D^{(2K+2)}` Siegel-Zero Gates):**
    1. **Double-Integrated `M_D^{(2)}` Gate:** `0 < M_D(1)` and `∀ u ∈ (0, 1], 0 ≤ M_D^{(2)}(u)`
       unconditionally eliminates all Siegel zeros on `[1/2, 1)` (even when `M_D^{(1)}` dips negative!).
    2. **All-Order `M_D^{(2K+2)}` Gate:** `0 < M_D(1)`, `∀ j ≤ K, 0 ≤ M_D^{(2j+1)}(1)`, and
       `∀ u ∈ (0, 1], 0 ≤ M_D^{(2K+2)}(u)` unconditionally eliminates all Siegel zeros on `[1/2, 1)`. -/
theorem exactFlicker_MD2_and_even_tower_siegel_zero_gate {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {wD : ℝ} (hwD : 0 < wD) :
    let h_D := epsteinClassNumberH D wD χZ
    (∀ (K : ℕ), 0 < exactFlickerMD D h_D wD χZ 1 →
      (∀ j ∈ Finset.range (K + 1), 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) →
      (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ exactFlickerMDTower (2 * K + 1) D h_D wD χZ u) →
      ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
    (0 < exactFlickerMD D h_D wD χZ 1 →
      (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ exactFlickerMD2 D h_D wD χZ u) →
      ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) := by
  intro h_D
  have hgate : ∀ (K : ℕ), 0 < exactFlickerMD D h_D wD χZ 1 →
      (∀ j ∈ Finset.range (K + 1), 0 ≤ exactFlickerMDTower (2 * j) D h_D wD χZ 1) →
      (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ exactFlickerMDTower (2 * K + 1) D h_D wD χZ u) →
      ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < 1 →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
    intro K hMD1 hpts hnn σ hσ_lo hσ_lt
    have hhc := (epsteinThetaZeroSlackContract_unconditional_discharge hD2 hprim hodd hinv hroot hlift hwD).1 σ hσ_lo hσ_lt
    have hid := (epstein_MD_even_tower_zero_slack_identity hD2 hprim hodd hinv hroot hlift hwD hσ_lo hσ_lt K).2
    have hint_nn : 0 ≤ ∫ u in Set.Ioc (0 : ℝ) 1,
        Real.cosh ((σ - 1 / 2) * Real.log (1 / u)) * exactFlickerMDTower (2 * K + 1) D h_D wD χZ u / u :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u hu =>
        div_nonneg (mul_nonneg (Real.cosh_pos _).le (hnn u hu)) hu.1.le
    have hsum_pos : 0 < ∑ j ∈ Finset.range (K + 1),
        (σ - 1 / 2) ^ (2 * j) * exactFlickerMDTower (2 * j) D h_D wD χZ 1 := by
      have h0mem : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos K)
      have hterm0 : 0 < (σ - 1 / 2) ^ (2 * 0) * exactFlickerMDTower (2 * 0) D h_D wD χZ 1 := by
        simpa [exactFlickerMDTower, logIterIntegral] using hMD1
      have hall_nn : ∀ j ∈ Finset.range (K + 1),
          0 ≤ (σ - 1 / 2) ^ (2 * j) * exactFlickerMDTower (2 * j) D h_D wD χZ 1 := fun j hj =>
        mul_nonneg (pow_nonneg (by linarith) _) (hpts j hj)
      have hle := Finset.single_le_sum hall_nn h0mem
      linarith
    have hrem_nn : 0 ≤ 2 * (σ - 1 / 2) ^ (2 * (K + 1)) *
        ∫ u in Set.Ioc (0 : ℝ) 1,
          Real.cosh ((σ - 1 / 2) * Real.log (1 / u)) * exactFlickerMDTower (2 * K + 1) D h_D wD χZ u / u :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) hint_nn
    have hprod_pos : 0 < wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ *
        (-riemannZeta (σ : ℂ)).re * (DirichletCharacter.LFunction χ (σ : ℂ)).re := by
      rw [hid]; linarith
    have hL_pos : 0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re :=
      (mul_pos_iff_of_pos_left hhc.hpref_pos).mp hprod_pos
    exact ⟨hL_pos, fun h0 => by rw [h0, Complex.zero_re] at hL_pos; exact lt_irrefl 0 hL_pos⟩
  refine ⟨hgate, fun hMD1 hMD2_nn σ hσ_lo hσ_lt => hgate 0 hMD1 ?_ ?_ σ hσ_lo hσ_lt⟩
  · intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hj)
    rw [hj0]; simpa [exactFlickerMDTower, logIterIntegral] using hMD1.le
  · simpa [exactFlickerMDTower, logIterIntegral, exactFlickerMD2] using hMD2_nn

-- ============================================================================
-- SECTION 2 (`GRH42.3`): PRIMEEX SQUARE-DEHYDRATION (`#023`) & INERT ANNIHILATION
-- ============================================================================

/-- PrimeEX Square-Dehydrated Epstein Divisor Sum over a finite set of primes `S`:
    `r_D^{[S]}(n) = ∑_{T ⊆ S, (∏_{p ∈ T} p)^2 ∣ n} (-1)^|T| r_D(n / (∏_{p ∈ T} p)^2)`. -/
def primeExSquareDehydratedEpsteinSum (S : Finset ℕ) (χZ : ℤ → ℤ) (n : ℕ) : ℤ :=
  ∑ T ∈ S.powerset,
    if (∏ p ∈ T, p) ^ 2 ∣ n then
      (-1 : ℤ) ^ T.card * epsteinDivisorSum χZ (n / (∏ p ∈ T, p) ^ 2)
    else 0

/-- PrimeEX square-dehydration Euler factor `∏_{p ∈ S} (1 - p^{-2σ})`. -/
noncomputable def primeExSquareEulerFactor (S : Finset ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ S, (1 - (p : ℝ) ^ (-(2 * σ)))

/-- PrimeEX-dehydrated critical-line integrated kernel
    `M_D^{[S]}(v) = ∑_{T ⊆ S} ((-1)^|T| / d_T) * M_D(v / d_T^2)`. -/
noncomputable def primeExDehydratedMD (S : Finset ℕ) (D : ℕ) (h wD : ℝ) (χZ : ℤ → ℤ) (v : ℝ) : ℝ :=
  ∑ T ∈ S.powerset,
    ((-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ)) *
      exactFlickerMD D h wD χZ (v / (((∏ p ∈ T, p : ℕ) : ℝ) ^ 2))

/-- Exact insertion recurrence for PrimeEX square-dehydration:
    `r_D^{[insert p S]}(n) = r_D^{[S]}(n) - (if p^2 ∣ n then r_D^{[S]}(n / p^2) else 0)`. -/
theorem primeExSquareDehydratedEpsteinSum_insert {S : Finset ℕ} {p : ℕ} (hpS : p ∉ S)
    (hp_pos : 0 < p) (χZ : ℤ → ℤ) (n : ℕ) :
    primeExSquareDehydratedEpsteinSum (insert p S) χZ n =
      primeExSquareDehydratedEpsteinSum S χZ n -
        if p ^ 2 ∣ n then primeExSquareDehydratedEpsteinSum S χZ (n / p ^ 2) else 0 := by
  unfold primeExSquareDehydratedEpsteinSum
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · have himg_eq :
          ∑ T ∈ S.powerset,
            (if (∏ q ∈ insert p T, q) ^ 2 ∣ n then
              (-1 : ℤ) ^ (insert p T).card * epsteinDivisorSum χZ (n / (∏ q ∈ insert p T, q) ^ 2)
            else 0) =
          -(if p ^ 2 ∣ n then
              ∑ T ∈ S.powerset,
                if (∏ q ∈ T, q) ^ 2 ∣ n / p ^ 2 then
                  (-1 : ℤ) ^ T.card * epsteinDivisorSum χZ ((n / p ^ 2) / (∏ q ∈ T, q) ^ 2)
                else 0
            else 0) := by
        split_ifs with hp2
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hpT : p ∉ T := fun h => hpS (Finset.mem_powerset.mp hT h)
          rw [Finset.prod_insert hpT, mul_pow, Finset.card_insert_of_notMem hpT, pow_succ (-1 : ℤ) T.card]
          have hdvd_iff : p ^ 2 * (∏ q ∈ T, q) ^ 2 ∣ n ↔ (∏ q ∈ T, q) ^ 2 ∣ n / p ^ 2 := by
            constructor
            · rintro ⟨k, hk⟩
              refine ⟨k, ?_⟩
              rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp_pos 2)]
            · rintro ⟨k, hk⟩
              have hdiv := Nat.mul_div_cancel' hp2
              refine ⟨k, ?_⟩
              rw [← hdiv, hk]; ring
          by_cases hd : (∏ q ∈ T, q) ^ 2 ∣ n / p ^ 2
          · have hd1 := hdvd_iff.mpr hd
            simp only [hd1, hd, ↓reduceIte, Nat.div_div_eq_div_mul]; ring
          · have hd1 : ¬ (p ^ 2 * (∏ q ∈ T, q) ^ 2 ∣ n) := fun h => hd (hdvd_iff.mp h)
            simp only [hd1, hd, ↓reduceIte, neg_zero]
        · rw [neg_zero]
          refine Finset.sum_eq_zero fun T hT => ?_
          have hpT : p ∉ T := fun h => hpS (Finset.mem_powerset.mp hT h)
          rw [Finset.prod_insert hpT, mul_pow]
          have hnd : ¬ (p ^ 2 * (∏ q ∈ T, q) ^ 2 ∣ n) := fun hd => hp2 (dvd_trans (dvd_mul_right _ _) hd)
          simp only [hnd, ↓reduceIte]
      rw [himg_eq]; ring
    · intro T₁ hT₁ T₂ hT₂ heq
      have hp1 : p ∉ T₁ := fun h => hpS (Finset.mem_powerset.mp hT₁ h)
      have hp2 : p ∉ T₂ := fun h => hpS (Finset.mem_powerset.mp hT₂ h)
      ext x
      have hmem := Finset.ext_iff.mp heq x
      simp only [Finset.mem_insert] at hmem
      constructor
      · intro hx; rcases hmem.mp (Or.inr hx) with rfl | hx2; exact absurd hx hp1; exact hx2
      · intro hx; rcases hmem.mpr (Or.inr hx) with rfl | hx1; exact absurd hx hp2; exact hx1
  · refine Finset.disjoint_left.mpr fun T hT1 hT2 => ?_
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
    exact hpS (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self p U))

/-- Multiplicativity of PrimeEX square-dehydration on coprime pairs `(a, b)`. -/
theorem primeExSquareDehydratedEpsteinSum_mul_of_coprime {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ)
    {a b : ℕ} (hcop : Nat.Coprime a b) :
    primeExSquareDehydratedEpsteinSum S χZ (a * b) =
      primeExSquareDehydratedEpsteinSum S χZ a * primeExSquareDehydratedEpsteinSum S χZ b := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    simp [primeExSquareDehydratedEpsteinSum, epsteinDivisorSum_mul_of_coprime hχ hcop]
  | @insert p S hpS ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [primeExSquareDehydratedEpsteinSum_insert hpS hp.pos,
      primeExSquareDehydratedEpsteinSum_insert hpS hp.pos,
      primeExSquareDehydratedEpsteinSum_insert hpS hp.pos, ih hS' hcop]
    have hnot_both : ¬ (p ^ 2 ∣ a ∧ p ^ 2 ∣ b) := fun ⟨ha, hb⟩ => by
      have hp1 : p ∣ a := dvd_trans (dvd_pow_self p (by norm_num)) ha
      have hp2 : p ∣ b := dvd_trans (dvd_pow_self p (by norm_num)) hb
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hp1 hp2
      rw [hcop.gcd_eq_one] at h1; exact hp.not_dvd_one h1
    by_cases ha : p ^ 2 ∣ a
    · have hb : ¬ (p ^ 2 ∣ b) := fun h => hnot_both ⟨ha, h⟩
      have hab : p ^ 2 ∣ a * b := dvd_mul_of_dvd_left ha b
      have hdiv_eq : a * b / p ^ 2 = (a / p ^ 2) * b := (Nat.div_mul_right_comm ha b).symm
      have hcop' : Nat.Coprime (a / p ^ 2) b := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ha)
      simp only [hab, ha, hb, ↓reduceIte, hdiv_eq, ih hS' hcop']; ring
    · by_cases hb : p ^ 2 ∣ b
      · have hab : p ^ 2 ∣ a * b := dvd_mul_of_dvd_right hb a
        have hdiv_eq : a * b / p ^ 2 = a * (b / p ^ 2) := by
          rw [mul_comm a b, ← Nat.div_mul_right_comm hb a, mul_comm]
        have hcop' : Nat.Coprime a (b / p ^ 2) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hb)
        simp only [hab, ha, hb, ↓reduceIte, hdiv_eq, ih hS' hcop']; ring
      · have hab : ¬ (p ^ 2 ∣ a * b) := fun h => by
          have hp_ab : p ∣ a * b := dvd_trans (dvd_pow_self p (by norm_num)) h
          rcases hp.dvd_mul.mp hp_ab with hpa | hpb
          · have hcb : Nat.Coprime (p ^ 2) b :=
              (hp.coprime_iff_not_dvd.mpr fun hpb => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)).pow_left 2
            exact ha (hcb.dvd_of_dvd_mul_right h)
          · have hca : Nat.Coprime (p ^ 2) a :=
              (hp.coprime_iff_not_dvd.mpr fun hpa => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)).pow_left 2
            exact hb (hca.dvd_of_dvd_mul_left h)
        simp only [hab, ha, hb, ↓reduceIte]; ring

/-- Closed PrimeEX square-dehydrated prime-power formula:
    inert primes `p ∈ S` vanish identically for EVERY `e ≥ 1` (`r_D^{[S]}(p^e) = 0`)! -/
theorem primeExSquareDehydratedEpsteinSum_primePow {S : Finset ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q) {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ)
    {p : ℕ} (hp : Nat.Prime p) (e : ℕ) (he : 1 ≤ e) :
    0 ≤ primeExSquareDehydratedEpsteinSum S χZ (p ^ e) ∧
    (p ∈ S → χZ (p : ℤ) = -1 → primeExSquareDehydratedEpsteinSum S χZ (p ^ e) = 0) ∧
    (p ∈ S → χZ (p : ℤ) = 1 → primeExSquareDehydratedEpsteinSum S χZ (p ^ e) = 2) ∧
    (p ∈ S → χZ (p : ℤ) = 0 → primeExSquareDehydratedEpsteinSum S χZ (p ^ e) = if e = 1 then 1 else 0) := by
  have hnot_mem : ∀ {U : Finset ℕ}, (∀ q ∈ U, Nat.Prime q) → p ∉ U → ∀ k : ℕ,
      primeExSquareDehydratedEpsteinSum U χZ (p ^ k) = epsteinDivisorSum χZ (p ^ k) := by
    intro U hU hpU k
    induction U using Finset.induction_on with
    | empty => simp [primeExSquareDehydratedEpsteinSum]
    | @insert q U hqU ih =>
      have hq : Nat.Prime q := hU q (Finset.mem_insert_self q U)
      have hne : q ≠ p := fun h => hpU (h ▸ Finset.mem_insert_self q U)
      have hndvd : ¬ (q ^ 2 ∣ p ^ k) := fun h => by
        have hqp : q ∣ p := hq.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q (by norm_num)) h)
        exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
      rw [primeExSquareDehydratedEpsteinSum_insert hqU hq.pos]; simp only [hndvd, ↓reduceIte, sub_zero]
      exact ih (fun r hr => hU r (Finset.mem_insert_of_mem hr)) fun h => hpU (Finset.mem_insert_of_mem h)
  by_cases hpS : p ∈ S
  · set S' := S.erase p
    have hpS' : p ∉ S' := Finset.notMem_erase p S
    have hS_eq : insert p S' = S := Finset.insert_erase hpS
    have hS'_pr : ∀ q ∈ S', Nat.Prime q := fun q hq => hS q (Finset.mem_of_mem_erase hq)
    rw [← hS_eq, primeExSquareDehydratedEpsteinSum_insert hpS' hp.pos, hnot_mem hS'_pr hpS' e]
    rcases Nat.eq_or_lt_of_le he with rfl | he2
    · have hnd : ¬ (p ^ 2 ∣ p ^ 1) := by
        rw [pow_one]; exact Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.one_lt])
      simp only [hnd, ↓reduceIte, sub_zero]
      obtain ⟨_, hnn, hsp, hin, hrm⟩ := epsteinDivisorSum_primePow hχ hp 1
      refine ⟨hnn, fun _ hm1 => by rw [hin hm1]; simp, fun _ h1 => by rw [hsp h1]; norm_num,
        fun _ h0 => by rw [hrm h0]⟩
    · have hd2 : p ^ 2 ∣ p ^ e := pow_dvd_pow p (by lia)
      have hdiv : p ^ e / p ^ 2 = p ^ (e - 2) := by
        rw [show p ^ e = p ^ 2 * p ^ (e - 2) by rw [← pow_add, show 2 + (e - 2) = e by lia],
          Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
      simp only [hd2, ↓reduceIte]; rw [hdiv, hnot_mem hS'_pr hpS' (e - 2)]
      obtain ⟨_, _, hsp_e, hin_e, hrm_e⟩ := epsteinDivisorSum_primePow hχ hp e
      obtain ⟨_, _, hsp_2, hin_2, hrm_2⟩ := epsteinDivisorSum_primePow hχ hp (e - 2)
      have hmod_eq : (e - 2) % 2 = e % 2 := by
        have hsum : e = (e - 2) + 2 := by lia
        conv_rhs => rw [hsum]
        rw [Nat.add_mod_right]
      have h_in : χZ (p : ℤ) = -1 → epsteinDivisorSum χZ (p ^ e) - epsteinDivisorSum χZ (p ^ (e - 2)) = 0 := fun hm1 => by
        rw [hin_e hm1, hin_2 hm1, hmod_eq, sub_self]
      have h_sp : χZ (p : ℤ) = 1 → epsteinDivisorSum χZ (p ^ e) - epsteinDivisorSum χZ (p ^ (e - 2)) = 2 := fun h1 => by
        rw [hsp_e h1, hsp_2 h1]
        have hcast : ((e - 2 : ℕ) : ℤ) = (e : ℤ) - 2 := by exact_mod_cast Nat.cast_sub (by lia : 2 ≤ e)
        rw [hcast]; ring
      have hne1 : e ≠ 1 := by lia
      have h_rm : χZ (p : ℤ) = 0 → epsteinDivisorSum χZ (p ^ e) - epsteinDivisorSum χZ (p ^ (e - 2)) =
          if e = 1 then 1 else 0 := fun h0 => by
        rw [hrm_e h0, hrm_2 h0, sub_self]; simp only [hne1, ↓reduceIte]
      have hnn : 0 ≤ epsteinDivisorSum χZ (p ^ e) - epsteinDivisorSum χZ (p ^ (e - 2)) := by
        rcases hχ.prime_vals p hp with h1 | hm1 | h0
        · rw [h_sp h1]; norm_num
        · rw [h_in hm1]
        · rw [h_rm h0]; simp only [hne1, ↓reduceIte]; exact le_refl 0
      exact ⟨hnn, fun _ => h_in, fun _ => h_sp, fun _ => h_rm⟩
  · rw [hnot_mem hS hpS e]
    exact ⟨(epsteinDivisorSum_primePow hχ hp e).2.1, fun h => absurd h hpS,
      fun h => absurd h hpS, fun h => absurd h hpS⟩

/-- **`GRH42.3a` (Global Nonnegativity, 100% Inert-Square Annihilation & `#023` `DehydratingPrimeEx` Bridge):** -/
theorem primeExSquareDehydratedEpsteinSum_nonneg_and_inert_annihilation {S : Finset ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q) {χZ : ℤ → ℤ} (hχ : QuadMultCharZ χZ) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ primeExSquareDehydratedEpsteinSum S χZ n) ∧
    (∀ p ∈ S, ∀ n : ℕ, 1 ≤ n → χZ (p : ℤ) = -1 → p ∣ n →
      primeExSquareDehydratedEpsteinSum S χZ n = 0) ∧
    (∀ n : ℕ, 1 ≤ n → 0 < primeExSquareDehydratedEpsteinSum S χZ n →
      ∀ p ∈ S, χZ (p : ℤ) = -1 →
        p ∉ primeSupportFinset n ∧
        (dehydrateNat n).linMap p = 0 ∧ (dehydrateNat n).sqMap p = 0 ∧ (dehydrateNat n).cbMap p = 0) := by
  have hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ primeExSquareDehydratedEpsteinSum S χZ n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn1
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · have h1 : primeExSquareDehydratedEpsteinSum S χZ 1 = 1 := by
          unfold primeExSquareDehydratedEpsteinSum
          rw [Finset.sum_eq_single (∅ : Finset ℕ)]
          · simp [epsteinDivisorSum, hχ.map_one]
          · intro T hT hTne
            obtain ⟨q, hqT⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
            have hq : Nat.Prime q := hS q (Finset.mem_powerset.mp hT hqT)
            have hge2 : 2 ≤ ∏ r ∈ T, r := by
              have hq_dvd : q ∣ ∏ r ∈ T, r := Finset.dvd_prod_of_mem _ hqT
              have hprod_pos : 0 < ∏ r ∈ T, r := Finset.prod_pos fun r hr => (hS r (Finset.mem_powerset.mp hT hr)).pos
              exact le_trans hq.two_le (Nat.le_of_dvd hprod_pos hq_dvd)
            have hnd : ¬ ((∏ r ∈ T, r) ^ 2 ∣ 1) := fun hd => by have := Nat.le_of_dvd zero_lt_one hd; nlinarith
            simp only [hnd, ↓reduceIte]
          · intro hem; exact absurd (Finset.empty_mem_powerset S) hem
        rw [h1]; norm_num
      · set p := n.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by lia)
        set e := n.factorization p
        have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by lia) (Nat.minFac_dvd n)
        set m := n / p ^ e
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.ordProj_le p (by lia)) (pow_pos hp.pos _)
        have hm_lt : m < n := Nat.div_lt_self (by lia) (one_lt_pow₀ hp.one_lt (by lia))
        have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp (by lia)).pow_left e
        have hmul := primeExSquareDehydratedEpsteinSum_mul_of_coprime hS hχ hcop
        rw [Nat.ordProj_mul_ordCompl_eq_self n p] at hmul
        rw [hmul]
        exact mul_nonneg (primeExSquareDehydratedEpsteinSum_primePow hS hχ hp e he1).1 (ih m hm_lt hm1)
  have hinert : ∀ p ∈ S, ∀ n : ℕ, 1 ≤ n → χZ (p : ℤ) = -1 → p ∣ n →
      primeExSquareDehydratedEpsteinSum S χZ n = 0 := by
    intro p hpS n hn1 hm1 hpn
    have hp : Nat.Prime p := hS p hpS
    set e := n.factorization p
    have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by lia) hpn
    have hcop : Nat.Coprime (p ^ e) (n / p ^ e) := (Nat.coprime_ordCompl hp (by lia)).pow_left e
    have hmul := primeExSquareDehydratedEpsteinSum_mul_of_coprime hS hχ hcop
    rw [Nat.ordProj_mul_ordCompl_eq_self n p] at hmul
    rw [hmul, (primeExSquareDehydratedEpsteinSum_primePow hS hχ hp e he1).2.1 hpS hm1, zero_mul]
  refine ⟨hnn, hinert, fun n hn1 hpos p hpS hm1 => ?_⟩
  have hndvd : ¬ (p ∣ n) := fun hpn => (hinert p hpS n hn1 hm1 hpn ▸ hpos).false
  have hnotmem : p ∉ primeSupportFinset n := by
    unfold primeSupportFinset
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1]
    exact fun h => hndvd h.2
  have hsum_e := dehydrateNat_exponent_sum_eq_eDepthExec n p
  have he0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p = 0 := by
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec
    cases hn_eq : n with
    | zero => lia
    | succ k =>
      unfold Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthAux
      have hmod : (k + 1) % p ≠ 0 := fun hm => hndvd (hn_eq ▸ Nat.dvd_of_mod_eq_zero hm)
      simp [hmod]
  rw [he0] at hsum_e
  exact ⟨hnotmem, by lia, by lia, by lia⟩

private theorem prod_one_sub_eq_sum_powerset (S : Finset ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ S, (1 - f p)) = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (∏ p ∈ T, f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have himg : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (insert p T).card * ∏ q ∈ insert p T, f q) =
            -(f p * ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hpT : p ∉ T := fun h => hpS (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem hpT, Finset.prod_insert hpT, pow_succ]; ring
        rw [himg]; ring
      · intro T₁ hT₁ T₂ hT₂ heq
        have hp1 : p ∉ T₁ := fun h => hpS (Finset.mem_powerset.mp hT₁ h)
        have hp2 : p ∉ T₂ := fun h => hpS (Finset.mem_powerset.mp hT₂ h)
        ext x; have hm := Finset.ext_iff.mp heq x; simp only [Finset.mem_insert] at hm
        constructor
        · intro hx; rcases hm.mp (Or.inr hx) with rfl | hx2; exact absurd hx hp1; exact hx2
        · intro hx; rcases hm.mpr (Or.inr hx) with rfl | hx1; exact absurd hx hp2; exact hx1
    · refine Finset.disjoint_left.mpr fun T hT1 hT2 => ?_
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
      exact hpS (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self p U))

/-- **`GRH42.3b` (Exact PrimeEX-Dehydrated `M_D^{[S]}` Series Identity & Strictly Positive Euler Factor):**
    For EVERY finite set of primes `S`:
    1. `0 < primeExSquareEulerFactor S σ` for all `σ ≥ 1/2`;
    2. `primeExDehydratedMD S D h wD χZ v = 2 h (∏_{p ∈ S} (1 - p^{-2})) √v
       - (w_D D^{1/4} / √2) ∑_{n ≥ 1} (r_D^{[S]}(n) / √n) erfc(√(2π n / (v √D)))` identically;
    3. Multiplying the discharged `GRH42.1` / `GRH42.2` Siegel-zero identity by
       `primeExSquareEulerFactor S σ > 0` preserves strict positivity on `[1/2, 1)`. -/
theorem primeExDehydratedMD_exact_series_and_euler_pos {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → 0 < primeExSquareEulerFactor S σ) ∧
    (∀ (h wD v : ℝ), 0 < v →
      primeExDehydratedMD S D h wD χZ v =
        2 * h * primeExSquareEulerFactor S 1 * Real.sqrt v -
          (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
            ∑' n : ℕ, ((primeExSquareDehydratedEpsteinSum S χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
              erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))) ∧
    (∀ {wD : ℝ}, 0 < wD → ∀ {σ : ℝ}, (1 / 2 : ℝ) ≤ σ → σ < 1 →
      0 < primeExSquareEulerFactor S σ *
        (wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re) ∧
      (0 < primeExSquareEulerFactor S σ *
          (wD * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ * (-riemannZeta (σ : ℂ)).re *
            (DirichletCharacter.LFunction χ (σ : ℂ)).re) →
        0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re ∧ DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hprops := isRealCharLift_props hD2 hlift
  have heuler_pos : ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → 0 < primeExSquareEulerFactor S σ := fun σ hσ => by
    unfold primeExSquareEulerFactor
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
    have hlt1 : (p : ℝ) ^ (-(2 * σ)) < 1 := by
      rw [Real.rpow_neg (by linarith)]
      have h1 : (1 : ℝ) < (p : ℝ) ^ (2 * σ) := Real.one_lt_rpow (by linarith) (by linarith)
      exact inv_lt_one_of_one_lt₀ h1
    linarith
  have hseries_eq : ∀ (h wD v : ℝ), 0 < v →
      primeExDehydratedMD S D h wD χZ v =
        2 * h * primeExSquareEulerFactor S 1 * Real.sqrt v -
          (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
            ∑' n : ℕ, ((primeExSquareDehydratedEpsteinSum S χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
              erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))) := by
    intro h wD v hv
    let dOf : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
    have hd_pos : ∀ T ∈ S.powerset, 0 < dOf T := fun T hT =>
      Finset.prod_pos fun p hp => (hS p (Finset.mem_powerset.mp hT hp)).pos
    -- Rewrite each `T`-summand in `primeExDehydratedMD` as a masked `tsum` over `n : ℕ`
    let termT : Finset ℕ → ℕ → ℝ := fun T n =>
      ((if (dOf T) ^ 2 ∣ (n + 1) then
          (-1 : ℤ) ^ T.card * epsteinDivisorSum χZ ((n + 1) / (dOf T) ^ 2)
        else 0 : ℤ) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) *
        erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ))))
    have hT_reidx : ∀ T ∈ S.powerset,
        Summable (termT T) ∧
        ((-1 : ℝ) ^ T.card / (dOf T : ℝ)) *
            ∑' m : ℕ, ((epsteinDivisorSum χZ (m + 1) : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
              erfcR (Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ((v / (dOf T : ℝ) ^ 2) * Real.sqrt (D : ℝ)))) =
          ∑' n : ℕ, termT T n := fun T hT => by
      have hd0 : 0 < dOf T := hd_pos T hT
      have hdR : (0 : ℝ) < (dOf T : ℝ) := Nat.cast_pos.mpr hd0
      have hvT : 0 < v / (dOf T : ℝ) ^ 2 := by positivity
      have hs_m := ((exactFlickerMD_eq_Ioi_integral_and_bound hD2 hprops.2.1 hprops.2.2.1 h wD).1 (v / (dOf T : ℝ) ^ 2) hvT).1
      let emb : ℕ → ℕ := fun m => (dOf T) ^ 2 * (m + 1) - 1
      have hemb_inj : Function.Injective emb := fun m₁ m₂ h => by
        dsimp only [emb] at h
        have h1 : 1 ≤ (dOf T) ^ 2 * (m₁ + 1) := by nlinarith
        have h2 : 1 ≤ (dOf T) ^ 2 * (m₂ + 1) := by nlinarith
        have hmul : (dOf T) ^ 2 * (m₁ + 1) = (dOf T) ^ 2 * (m₂ + 1) := by lia
        have := Nat.eq_of_mul_eq_mul_left (pow_pos hd0 2) hmul; lia
      have hterm_zero : ∀ n : ℕ, n ∉ Set.range emb → termT T n = 0 := fun n hn => by
        dsimp only [termT]
        have hnd : ¬ ((dOf T) ^ 2 ∣ n + 1) := by
          rintro ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · simp at hq
            · exact hqp
          exact hn ⟨q - 1, by dsimp only [emb]; rw [Nat.sub_add_cancel hq1, ← hq]; simp⟩
        simp only [hnd, ↓reduceIte, Int.cast_zero, zero_div, zero_mul]
      have hterm_comp : ∀ m : ℕ, termT T (emb m) =
          ((-1 : ℝ) ^ T.card / (dOf T : ℝ)) *
            (((epsteinDivisorSum χZ (m + 1) : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
              erfcR (Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ((v / (dOf T : ℝ) ^ 2) * Real.sqrt (D : ℝ))))) := fun m => by
        dsimp only [termT, emb]
        have hpos1 : 1 ≤ (dOf T) ^ 2 * (m + 1) := by nlinarith
        have hdvd : (dOf T) ^ 2 ∣ (dOf T) ^ 2 * (m + 1) := dvd_mul_right _ _
        rw [Nat.sub_add_cancel hpos1]; simp only [hdvd, ↓reduceIte]; rw [Nat.mul_div_cancel_left _ (pow_pos hd0 2)]
        have hsq_cast : Real.sqrt ((((dOf T) ^ 2 * (m + 1) : ℕ) : ℝ)) = (dOf T : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdR.le]
        have harg_eq : 2 * Real.pi * ((((dOf T) ^ 2 * (m + 1) : ℕ) : ℝ)) / (v * Real.sqrt (D : ℝ)) =
            2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ((v / (dOf T : ℝ) ^ 2) * Real.sqrt (D : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_pow]; field_simp [hv.ne', hsrD.ne', hdR.ne']
        rw [hsq_cast, harg_eq]; push_cast; field_simp [hdR.ne']
      have hs_comp : Summable (termT T ∘ emb) :=
        (hs_m.mul_left ((-1 : ℝ) ^ T.card / (dOf T : ℝ))).congr fun m => (hterm_comp m).symm
      have hs_n : Summable (termT T) :=
        (Function.Injective.summable_iff hemb_inj hterm_zero).mp hs_comp
      have hsupp : Function.support (termT T) ⊆ Set.range emb := fun n hn =>
        by_contra fun hnr => hn (hterm_zero n hnr)
      refine ⟨hs_n, ?_⟩
      rw [← tsum_mul_left, ← tsum_congr hterm_comp, Function.Injective.tsum_eq hemb_inj hsupp]
    unfold primeExDehydratedMD exactFlickerMD
    have hsplit : ∑ T ∈ S.powerset,
        ((-1 : ℝ) ^ T.card / (dOf T : ℝ)) *
          (2 * h * Real.sqrt (v / (dOf T : ℝ) ^ 2) -
            (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
              ∑' m : ℕ, ((epsteinDivisorSum χZ (m + 1) : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                erfcR (Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ) / ((v / (dOf T : ℝ) ^ 2) * Real.sqrt (D : ℝ))))) =
        (∑ T ∈ S.powerset, ((-1 : ℝ) ^ T.card / (dOf T : ℝ)) * (2 * h * Real.sqrt (v / (dOf T : ℝ) ^ 2))) -
          (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) *
            ∑ T ∈ S.powerset, ∑' n : ℕ, termT T n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [mul_sub, mul_left_comm ((-1 : ℝ) ^ T.card / (dOf T : ℝ)) (wD * (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2), (hT_reidx T hT).2]
    change (∑ T ∈ S.powerset, ((-1 : ℝ) ^ T.card / (dOf T : ℝ)) * _) = _
    rw [hsplit]
    have hlead : (∑ T ∈ S.powerset, ((-1 : ℝ) ^ T.card / (dOf T : ℝ)) * (2 * h * Real.sqrt (v / (dOf T : ℝ) ^ 2))) =
        2 * h * primeExSquareEulerFactor S 1 * Real.sqrt v := by
      have hterm_l : ∀ T ∈ S.powerset,
          ((-1 : ℝ) ^ T.card / (dOf T : ℝ)) * (2 * h * Real.sqrt (v / (dOf T : ℝ) ^ 2)) =
            (2 * h * Real.sqrt v) * ((-1 : ℝ) ^ T.card * (∏ p ∈ T, (p : ℝ) ^ (-(2 * (1 : ℝ))))) := fun T hT => by
        have hdR : (0 : ℝ) < (dOf T : ℝ) := Nat.cast_pos.mpr (hd_pos T hT)
        rw [Real.sqrt_div hv.le, Real.sqrt_sq hdR.le]
        have hprod_p : (∏ p ∈ T, (p : ℝ) ^ (-(2 * (1 : ℝ)))) = ((dOf T : ℝ) ^ 2)⁻¹ := by
          dsimp only [dOf]
          have h1 : ∀ p ∈ T, (p : ℝ) ^ (-(2 * (1 : ℝ))) = ((p : ℝ) ^ 2)⁻¹ := fun p hp => by
            have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
            rw [mul_one, Real.rpow_neg hp0, Real.rpow_two]
          rw [Finset.prod_congr rfl h1, Finset.prod_inv_distrib, Nat.cast_prod, Finset.prod_pow]
        rw [hprod_p]; field_simp [hdR.ne']
      rw [Finset.sum_congr rfl hterm_l, ← Finset.mul_sum, ← prod_one_sub_eq_sum_powerset]
      unfold primeExSquareEulerFactor; ring
    have htail : (∑ T ∈ S.powerset, ∑' n : ℕ, termT T n) =
        ∑' n : ℕ, ((primeExSquareDehydratedEpsteinSum S χZ (n + 1) : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          erfcR (Real.sqrt (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (v * Real.sqrt (D : ℝ)))) := by
      rw [← Summable.tsum_finsetSum fun T hT => (hT_reidx T hT).1]
      refine tsum_congr fun n => ?_
      dsimp only [termT]; unfold primeExSquareDehydratedEpsteinSum
      rw [← Finset.sum_mul, ← Finset.sum_div]; push_cast; rfl
    rw [hlead, htail]
  refine ⟨heuler_pos, hseries_eq, fun {wD} hwD {σ} hσ_lo hσ_lt => ?_⟩
  have hhc := (epsteinThetaZeroSlackContract_unconditional_discharge hD2 hprim hodd hinv hroot hlift hwD).1 σ hσ_lo hσ_lt
  have hpos := mul_pos (heuler_pos σ hσ_lo) hhc.hpref_pos
  refine ⟨hpos, fun hprod => ?_⟩
  rw [← mul_assoc] at hprod
  have hL_pos : 0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re := (mul_pos_iff_of_pos_left hpos).mp hprod
  exact ⟨hL_pos, fun h0 => by rw [h0, Complex.zero_re] at hL_pos; exact lt_irrefl 0 hL_pos⟩

end

#print axioms epstein_MD_even_tower_zero_slack_identity
#print axioms exactFlicker_MD2_and_even_tower_siegel_zero_gate
#print axioms primeExSquareDehydratedEpsteinSum_insert
#print axioms primeExSquareDehydratedEpsteinSum_mul_of_coprime
#print axioms primeExSquareDehydratedEpsteinSum_primePow
#print axioms primeExSquareDehydratedEpsteinSum_nonneg_and_inert_annihilation
#print axioms primeExDehydratedMD_exact_series_and_euler_pos

end ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinIteratedTowerAndPrimeExDehydration
