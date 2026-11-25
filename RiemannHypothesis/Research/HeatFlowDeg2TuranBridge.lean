module

public import RiemannHypothesis.Research.DeBruijnNewmanHeatFlowOperators
public import RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HeatFlowDeg2TuranBridge

open Complex Real MeasureTheory Filter Topology
open scoped Classical BigOperators

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.DeBruijnNewmanHeatFlowOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem

@[expose] public section

/-!
# GRH23 Stage 10a: All-`t` All-`n` Heat-Flow Degree-2 Turán & Radial Log-Slope Bridge

Formalizes the unconditional heat-flow extension of Csordás–Norfolk–Varga (1986) for
de Bruijn–Newman's Pólya transform `H_t(z) = \int_0^\infty exp(t u^2) \Phi_*(u) \cos(zu) du`:
for EVERY real time `t : ℝ` (including arbitrarily negative `t < 0` where zeros leave `ℝ`,
as well as positive `t > t_LC(ξ)` where kernel log-concavity fails — `G1-GUARD-02`/`G1-GUARD-03`)
and EVERY moment order `n : ℕ`:
  1. The radial log-slope `-L_t'(u)/u = -2t + (-L_0'(u)/u)` stays strictly monotone on `(0, ∞)`;
  2. `0 < heatFlowGamma polyaKernelPhi t n`;
  3. `heatFlowGamma polyaKernelPhi t n * heatFlowGamma polyaKernelPhi t (n + 2) ≤ (heatFlowGamma polyaKernelPhi t (n + 1))^2`;
  4. `IsHyperbolicRealPoly (jensenPoly (heatFlowGamma polyaKernelPhi t) 2 n)` (degree-2 Jensen hyperbolicity).
-/

private theorem polyaKernelPhiDeriv_superExp_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      |polyaKernelPhiDeriv u| ≤ C * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u) := by
  have hgeo : Summable (fun m : ℕ => Real.exp (-(Real.pi / 4)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  set C : ℝ := 2940 * ∑' m : ℕ, Real.exp (-(Real.pi / 4)) ^ m
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (tsum_nonneg fun m => pow_nonneg (Real.exp_pos _).le m)
  refine ⟨C, hC, fun u hu => ?_⟩
  have hterm : ∀ m : ℕ,
      ‖2 * Real.exp (u / 2) *
          (-8 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 3 +
            30 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
            15 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        (2940 * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u)) * Real.exp (-(Real.pi / 4)) ^ m := by
    intro m
    set x : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have hx3_le : x ^ 3 * Real.exp (-(x / 2)) ≤ 48 := by
      have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith) 4
      have hm := Finset.single_le_sum (f := fun j => (x / 2) ^ j / (Nat.factorial j : ℝ))
        (fun j _ => div_nonneg (pow_nonneg (by linarith) j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by norm_num : 3 < 4))
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac3] at hm
      have h1 : x ^ 3 / 48 ≤ Real.exp (x / 2) := by linarith [hm.trans hs]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hx13 : x ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]
    have hx23 : x ^ 2 ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]
    have hpoly : |-8 * x ^ 3 + 30 * x ^ 2 - 15 * x| ≤ 30 * (1 + x ^ 3) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have hpow_le : (1 + x ^ 3) * Real.exp (-(x / 2)) ≤ 49 := by
      have hle1 : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hm_ge : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    have heu : Real.exp u ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
    have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    have hexp_split : -(x / 2) ≤ -((Real.pi / 4) * Real.exp u) + -(Real.pi / 4) * (m : ℝ) := by
      dsimp only [x]
      have h1 : Real.exp u ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) := by nlinarith
      have h2 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) :=
        hm_ge.trans (le_mul_of_one_le_right (by positivity) he2u)
      nlinarith [Real.pi_pos]
    have hexp_x : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (2 : ℝ)), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (u / 2) * |-8 * x ^ 3 + 30 * x ^ 2 - 15 * x| * Real.exp (-x)
        ≤ 2 * Real.exp (u / 2) * (30 * (1 + x ^ 3)) * Real.exp (-x) := by gcongr
      _ = 60 * Real.exp (u / 2) * ((1 + x ^ 3) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
          rw [hexp_x]; ring
      _ ≤ 60 * Real.exp (u / 2) * 49 * Real.exp (-((Real.pi / 4) * Real.exp u) + -(Real.pi / 4) * (m : ℝ)) := by
          gcongr
      _ = (2940 * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u)) * Real.exp (-(Real.pi / 4)) ^ m := by
          rw [← Real.exp_natCast_mul, sub_eq_add_neg, Real.exp_add, Real.exp_add,
            show -(Real.pi / 4) * (m : ℝ) = (m : ℝ) * -(Real.pi / 4) by ring,
            show (1 / 2 : ℝ) * u = u / 2 by ring]
          ring
  have hsum_bd : Summable (fun m : ℕ =>
      (2940 * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u)) * Real.exp (-(Real.pi / 4)) ^ m) :=
    hgeo.mul_left _
  have hsum_term : Summable (fun m : ℕ =>
      2 * Real.exp (u / 2) *
        (-8 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 3 +
          30 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
          15 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))) :=
    Summable.of_norm_bounded hsum_bd hterm
  unfold polyaKernelPhiDeriv
  calc |∑' m : ℕ, 2 * Real.exp (u / 2) *
        (-8 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 3 +
          30 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
          15 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))|
      ≤ ∑' m : ℕ, ‖2 * Real.exp (u / 2) *
          (-8 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 3 +
            30 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2 -
            15 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ :=
        norm_tsum_le_tsum_norm hsum_term.norm
    _ ≤ ∑' m : ℕ, (2940 * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u)) * Real.exp (-(Real.pi / 4)) ^ m :=
        hsum_term.norm.tsum_le_tsum hterm hsum_bd
    _ = C * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u) := by
        rw [tsum_mul_left]; dsimp only [C]; ring

/-- **All-`t` All-`n` Heat-Flow Degree-2 Turán & Radial Log-Slope Theorem (`G1-GUARD-02` & `G1-GUARD-03`):**
    1. Across EVERY real heat-flow parameter `t : ℝ` and EVERY moment index `n : ℕ`:
       - `0 < heatFlowGamma polyaKernelPhi t n`;
       - `heatFlowGamma polyaKernelPhi t n * heatFlowGamma polyaKernelPhi t (n + 2) ≤ (heatFlowGamma polyaKernelPhi t (n + 1)) ^ 2`;
       - `IsHyperbolicRealPoly (jensenPoly (heatFlowGamma polyaKernelPhi t) 2 n)`.
    2. At `t = 0`, `heatFlowGamma polyaKernelPhi 0 n = xiPolyaJensenGamma n`, recovering `#123` / `GRH4b.3`.
    3. Moreover, the radial log-slope `-L_t'(u)/u` is monotone non-decreasing on `(0, ∞)` for ALL `t : ℝ`
       (invariant in `t`, even when zeros exit `ℝ` at `t < 0` or kernel log-concavity breaks at `t > t_LC(ξ)`). -/
theorem polyaKernelPhi_heatFlow_all_t_deg2_turan (t : ℝ) (n : ℕ) :
    0 < heatFlowGamma polyaKernelPhi t n ∧
    heatFlowGamma polyaKernelPhi t n * heatFlowGamma polyaKernelPhi t (n + 2) ≤
      heatFlowGamma polyaKernelPhi t (n + 1) ^ 2 ∧
    IsHyperbolicRealPoly (jensenPoly (heatFlowGamma polyaKernelPhi t) 2 n) ∧
    heatFlowGamma polyaKernelPhi 0 n = xiPolyaJensenGamma n ∧
    MonotoneOn (fun u : ℝ => -deriv (heatFlowLogKernel polyaKernelPhi t) u / u) (Set.Ioi 0) := by
  let Φ : ℝ → ℝ := heatFlowKernel polyaKernelPhi t
  let Φ' : ℝ → ℝ := fun u => Real.exp (t * u ^ 2) * (2 * t * u * polyaKernelPhi u + polyaKernelPhiDeriv u)
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u := fun u _ => by
    dsimp only [Φ, heatFlowKernel]
    exact mul_pos (Real.exp_pos _) (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u)
  have hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0 := by
    dsimp only [Φ, heatFlowKernel]
    exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousAt.mul
      (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 0).continuousAt).continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u := fun u hu =>
    (heatFlow_radialLogSlope_t_invariant.1 polyaKernelPhi polyaKernelPhiDeriv t u
      (Set.mem_Ioi.mp hu).ne' (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u)
      (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 u)).1
  have hint_mom : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k) * Φ u) (Set.Ioi 0) := fun k =>
    (heatFlowKernel_integrable polyaKernelPhi_isSuperExpPolyaKernel t 0 k).2.2
  have hpow_le_exp : ∀ (m : ℕ) (u : ℝ), 0 ≤ u → u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u := fun m u hu => by
    have h1 := Real.sum_le_exp_of_nonneg hu (m + 1)
    have h2 := Finset.single_le_sum (f := fun j => u ^ j / (Nat.factorial j : ℝ))
      (fun j _ => div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    linarith [(div_le_iff₀ hfac_pos).mp (h2.trans h1)]
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hint_der : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0) := fun k => by
    obtain ⟨C1, hC1, hbd1⟩ := polyaKernelPhiDeriv_superExp_bound
    obtain ⟨M1, _, hM1⟩ := double_exp_one_dom_quad_exp (by positivity : (0 : ℝ) < Real.pi / 4) t (1 / 2 + 1)
    have hae_phi' : AEStronglyMeasurable polyaKernelPhiDeriv (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hae0 := (polyaKernelPhi_integrable_and_tendsto 0).2.1.aestronglyMeasurable
      have heq0 : (fun u : ℝ => u ^ 0 * polyaKernelPhiDeriv u) = polyaKernelPhiDeriv := by
        ext u; ring
      rwa [heq0] at hae0
    have hcont_pre : ContinuousOn (fun u : ℝ => u ^ (2 * k + 1) * Real.exp (t * u ^ 2)) (Set.Ioi 0) :=
      (continuous_pow (2 * k + 1)).continuousOn.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn
    have hae2 : AEStronglyMeasurable
        (fun u : ℝ => u ^ (2 * k + 1) * Real.exp (t * u ^ 2) * polyaKernelPhiDeriv u)
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (hcont_pre.aestronglyMeasurable measurableSet_Ioi).mul hae_phi'
    have hint_t2 : IntegrableOn (fun u : ℝ => u ^ (2 * k + 1) * Real.exp (t * u ^ 2) * polyaKernelPhiDeriv u)
        (Set.Ioi 0) := by
      refine (hint_e.const_mul ((Nat.factorial (2 * k + 1) : ℝ) * C1 * M1)).mono' hae2
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 _), abs_of_pos (Real.exp_pos _), mul_assoc]
      calc u ^ (2 * k + 1) * (Real.exp (t * u ^ 2) * |polyaKernelPhiDeriv u|)
          ≤ ((Nat.factorial (2 * k + 1) : ℝ) * Real.exp u) *
              (Real.exp (t * u ^ 2) * (C1 * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u))) :=
            mul_le_mul (hpow_le_exp (2 * k + 1) u hu0)
              (mul_le_mul_of_nonneg_left (hbd1 u hu0) (Real.exp_pos _).le) (by positivity) (by positivity)
        _ = (Nat.factorial (2 * k + 1) : ℝ) * C1 *
              Real.exp (t * u ^ 2 + (1 / 2 + 1) * u - (Real.pi / 4) * Real.exp u) := by
            rw [show (Nat.factorial (2 * k + 1) : ℝ) * Real.exp u *
                  (Real.exp (t * u ^ 2) * (C1 * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u))) =
                (Nat.factorial (2 * k + 1) : ℝ) * C1 *
                  (Real.exp u * Real.exp (t * u ^ 2) * Real.exp (1 / 2 * u - (Real.pi / 4) * Real.exp u)) by ring,
              ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
        _ ≤ (Nat.factorial (2 * k + 1) : ℝ) * C1 * (M1 * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left (hM1 u hu0) (by positivity)
        _ = (Nat.factorial (2 * k + 1) : ℝ) * C1 * M1 * Real.exp (-u) := by ring
    have hint_t1 : IntegrableOn (fun u : ℝ => (2 * t) * (u ^ (2 * (k + 1)) * Φ u)) (Set.Ioi 0) :=
      (hint_mom (k + 1)).const_mul (2 * t)
    refine (hint_t1.add hint_t2).congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply, Φ, Φ', heatFlowKernel]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]
    ring
  have htend : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0) := fun k => by
    obtain ⟨_, C0, c0, A0, hC0, hc0, hbd0⟩ := polyaKernelPhi_isSuperExpPolyaKernel
    obtain ⟨M0, _, hM0⟩ := double_exp_one_dom_quad_exp hc0 t (A0 + 1)
    have hbd_u : ∀ᶠ u : ℝ in atTop,
        ‖u ^ (2 * k + 1) * Φ u‖ ≤ (Nat.factorial (2 * k + 1) : ℝ) * C0 * M0 * Real.exp (-u) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu _)]
      dsimp only [Φ, heatFlowKernel]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc u ^ (2 * k + 1) * (Real.exp (t * u ^ 2) * |polyaKernelPhi u|)
          ≤ ((Nat.factorial (2 * k + 1) : ℝ) * Real.exp u) *
              (Real.exp (t * u ^ 2) * (C0 * Real.exp (A0 * u - c0 * Real.exp u))) :=
            mul_le_mul (hpow_le_exp (2 * k + 1) u hu)
              (mul_le_mul_of_nonneg_left (hbd0 u hu) (Real.exp_pos _).le) (by positivity) (by positivity)
        _ = (Nat.factorial (2 * k + 1) : ℝ) * C0 *
              Real.exp (t * u ^ 2 + (A0 + 1) * u - c0 * Real.exp u) := by
            rw [show (Nat.factorial (2 * k + 1) : ℝ) * Real.exp u *
                  (Real.exp (t * u ^ 2) * (C0 * Real.exp (A0 * u - c0 * Real.exp u))) =
                (Nat.factorial (2 * k + 1) : ℝ) * C0 *
                  (Real.exp u * Real.exp (t * u ^ 2) * Real.exp (A0 * u - c0 * Real.exp u)) by ring,
              ← Real.exp_add, ← Real.exp_add]
            congr 2; ring
        _ ≤ (Nat.factorial (2 * k + 1) : ℝ) * C0 * (M0 * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left (hM0 u hu) (by positivity)
        _ = (Nat.factorial (2 * k + 1) : ℝ) * C0 * M0 * Real.exp (-u) := by ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd_u ?_)
    have h0 : (0 : ℝ) = (Nat.factorial (2 * k + 1) : ℝ) * C0 * M0 * 0 := by ring
    rw [h0]
    exact tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hmono_F : MonotoneOn (fun u : ℝ => -Φ' u / (u * Φ u)) (Set.Ioi 0) := by
    have heq : Set.EqOn (fun u : ℝ => -Φ' u / (u * Φ u))
        (fun u : ℝ => -2 * t + (-polyaKernelPhiDeriv u / (u * polyaKernelPhi u))) (Set.Ioi 0) :=
      fun u hu => (heatFlow_radialLogSlope_t_invariant.1 polyaKernelPhi polyaKernelPhiDeriv t u
        (Set.mem_Ioi.mp hu).ne' (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u)
        (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 u)).2
    intro a ha b hb hab
    rw [heq ha, heq hb]
    exact add_le_add_right (polyaKernelPhi_radial_logSlope_monotone ha hb hab) (-2 * t)
  have hmain := turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone
    hpos hcont0 hderiv hint_mom hint_der htend hmono_F n
  have h0_eq : heatFlowGamma polyaKernelPhi 0 n = xiPolyaJensenGamma n := by
    unfold heatFlowGamma heatFlowKernel xiPolyaJensenGamma xiPolyaMoments; simp
  have hL_eq : Set.EqOn (fun u : ℝ => -deriv (heatFlowLogKernel polyaKernelPhi t) u / u)
      (fun u : ℝ => -Φ' u / (u * Φ u)) (Set.Ioi 0) := fun u hu => by
    have hd : HasDerivAt (heatFlowLogKernel polyaKernelPhi t) (Φ' u / Φ u) u := by
      unfold heatFlowLogKernel; exact (hderiv u hu).log (hpos u hu).ne'
    dsimp only
    rw [hd.deriv]
    field_simp [(Set.mem_Ioi.mp hu).ne', (hpos u hu).ne']
  exact ⟨hmain.1, hmain.2.1, hmain.2.2, h0_eq, hmono_F.congr hL_eq.symm⟩

end

#print axioms polyaKernelPhi_heatFlow_all_t_deg2_turan

end ExactFlickerTheorem.RiemannHypothesis.Research.HeatFlowDeg2TuranBridge
