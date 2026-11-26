module

public import RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelConcentrationEngine

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteLimitGORZBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims

@[expose] public section

/-!
# `GRH19b.2b` (Option A): Universal Log-Concave Exponential-Curvature Kernel Concentration Engine

Proves `logConcave_expCurvature_kernel_gorz`: combines `logConcave_kernel_cov_and_mode` with
mode-centered window curvature `K_n ≤ V_n'' ≤ M_n`, global convexity tail decay `exp(-c √n)`,
and `gorz_all_deg_eventually_hyperbolic` to establish all-degree (`∀ d ≥ 1`) eventual Jensen
hyperbolicity for any kernel satisfying the two-sided exponential-curvature sandwich.
-/

private theorem integrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self _ _))
      (integrable_finset_sum' s f fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

/-- Mode upper bound `u ≤ √(6 / c_lo) * √n` whenever `n ≥ 1`, `u ≥ 1`, and `-u L'(u) = 2n + 1`. -/
private theorem mode_le_sqrt_n {L : ℝ → ℝ} {c_lo u : ℝ} {n : ℕ}
    (hc_lo : 0 < c_lo) (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hL1_lo : ∀ t : ℝ, 0 ≤ t → (c_lo / 2) * (Real.exp (2 * t) - 1) ≤ -deriv L t)
    (hmode : -u * deriv L u = 2 * (n : ℝ) + 1) :
    u ≤ Real.sqrt (6 / c_lo) * Real.sqrt (n : ℝ) := by
  have he2u : (1 / 2 : ℝ) * Real.exp (2 * u) ≤ Real.exp (2 * u) - 1 := by
    have h1 := Real.exp_le_exp.mpr (show (2 : ℝ) ≤ 2 * u by linarith)
    have h2 := Real.add_one_le_exp (2 : ℝ); linarith
  have h1' : (c_lo / 4) * Real.exp (2 * u) ≤ -deriv L u := by
    have h1 := hL1_lo u (by linarith)
    have hmul := mul_le_mul_of_nonneg_left he2u (by positivity : 0 ≤ c_lo / 2)
    linarith
  have h2' : (c_lo / 4) * Real.exp (2 * u) * u ≤ 2 * (n : ℝ) + 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1' (by linarith : 0 ≤ u)
    linarith
  have h3' : (c_lo / 4) * Real.exp (2 * u) ≤ (c_lo / 4) * Real.exp (2 * u) * u := by
    have hnn : 0 ≤ (c_lo / 4) * Real.exp (2 * u) := by positivity
    nlinarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hexp_ub : Real.exp (2 * u) ≤ (12 / c_lo) * (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_lo]; linarith
  have hsq_le : 2 * u ^ 2 ≤ Real.exp (2 * u) := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * u) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum; nlinarith
  have hu2 : u ^ 2 ≤ (6 / c_lo) * (n : ℝ) := by
    have h12 : (12 / c_lo) * (n : ℝ) = 2 * ((6 / c_lo) * (n : ℝ)) := by ring
    linarith
  have hsq := Real.sqrt_le_sqrt hu2
  rwa [Real.sqrt_sq (by linarith), Real.sqrt_mul (by positivity)] at hsq

/-- Two-sided window curvature sandwich `Kn ≤ V''(y) ≤ Mn` on `y ∈ [y_n - δ, y_n + δ]` (`δ = 1/(2u)`). -/
private theorem logConcave_window_curv_sandwich {L : ℝ → ℝ} {c_lo C_1 C_hi u y : ℝ} {n : ℕ}
    (hc_lo : 0 < c_lo) (hC1 : 0 < C_1) (hChi : 0 < C_hi)
    (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hL1_np : ∀ t : ℝ, 0 ≤ t → deriv L t ≤ 0)
    (hL1_lo : ∀ t : ℝ, 0 ≤ t → (c_lo / 2) * (Real.exp (2 * t) - 1) ≤ -deriv L t)
    (hL1_hi : ∀ t : ℝ, 0 ≤ t → -deriv L t ≤ C_1 * Real.exp (2 * t))
    (hL2_lo : ∀ t : ℝ, 0 ≤ t → c_lo * Real.exp (2 * t) ≤ -iteratedDeriv 2 L t)
    (hL2_hi : ∀ t : ℝ, 0 ≤ t → -iteratedDeriv 2 L t ≤ C_hi * Real.exp (2 * t))
    (hmode : -u * deriv L u = 2 * (n : ℝ) + 1)
    (hy : y ∈ Set.Icc (2 * Real.log u - 1 / (2 * u)) (2 * Real.log u + 1 / (2 * u))) :
    let Kn := (c_lo * Real.exp (-1) / (8 * C_1)) * (n : ℝ) * u
    let Mn := (12 * (C_1 + C_hi) * Real.exp 1 / c_lo) * (n : ℝ) * u
    Kn ≤ -(1 / 4 : ℝ) * Real.exp (y / 2) * deriv L (Real.exp (y / 2)) -
      (1 / 4 : ℝ) * Real.exp y * iteratedDeriv 2 L (Real.exp (y / 2)) ∧
    -(1 / 4 : ℝ) * Real.exp (y / 2) * deriv L (Real.exp (y / 2)) -
      (1 / 4 : ℝ) * Real.exp y * iteratedDeriv 2 L (Real.exp (y / 2)) ≤ Mn := by
  dsimp only
  set δ := 1 / (2 * u)
  set Kn := (c_lo * Real.exp (-1) / (8 * C_1)) * (n : ℝ) * u
  set Mn := (12 * (C_1 + C_hi) * Real.exp 1 / c_lo) * (n : ℝ) * u
  set t := y - 2 * Real.log u
  have ht_abs : |t| ≤ δ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hδ2 : δ ≤ 1 / 2 := by dsimp only [δ]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  set w := Real.exp (y / 2)
  have hw_eq : w = u * Real.exp (t / 2) := by
    dsimp only [w, t]
    rw [show y / 2 = Real.log u + (y - 2 * Real.log u) / 2 by ring, Real.exp_add, Real.exp_log (by linarith)]
  have hw_pos : 0 < w := Real.exp_pos _
  have he_lo : (1 / 2 : ℝ) ≤ Real.exp (t / 2) := by
    have := Real.add_one_le_exp (t / 2); linarith [(abs_le.mp ht_abs).1]
  have he_hi : Real.exp (t / 2) ≤ 2 := by
    have hpos2 : (1 / 2 : ℝ) ≤ Real.exp (-(t / 2)) := by
      have := Real.add_one_le_exp (-(t / 2)); linarith [(abs_le.mp ht_abs).2]
    have hmul := mul_le_mul_of_nonneg_right hpos2 (Real.exp_pos (t / 2)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  have hdiff_w : |2 * (w - u)| ≤ 1 := by
    rw [hw_eq, show 2 * (u * Real.exp (t / 2) - u) = 2 * u * (Real.exp (t / 2) - 1) by ring,
      abs_mul, abs_of_pos (by linarith : 0 < 2 * u)]
    have he_sub : |Real.exp (t / 2) - 1| ≤ 2 * |t / 2| := by
      have h1 := exp_taylor_rem_abs_le 0 (t / 2)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        Nat.zero_add, pow_one, Nat.factorial_one] at h1
      have hmax : Real.exp (max (t / 2) 0) ≤ 2 := by
        rcases le_or_gt (t / 2) 0 with hle | hgt
        · rw [max_eq_right hle, Real.exp_zero]; norm_num
        · rw [max_eq_left hgt.le]; exact he_hi
      calc |Real.exp (t / 2) - 1| ≤ |t / 2| * Real.exp (max (t / 2) 0) := h1
        _ ≤ |t / 2| * 2 := mul_le_mul_of_nonneg_left hmax (abs_nonneg _)
        _ = 2 * |t / 2| := by ring
    calc 2 * u * |Real.exp (t / 2) - 1| ≤ 2 * u * (2 * |t / 2|) := mul_le_mul_of_nonneg_left he_sub (by linarith)
      _ = 2 * u * |t| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 2 * u * δ := mul_le_mul_of_nonneg_left ht_abs (by linarith)
      _ = 1 := by dsimp only [δ]; field_simp [(by linarith : u ≠ 0)]
  have hexp_w_lo : Real.exp (-1) * Real.exp (2 * u) ≤ Real.exp (2 * w) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdiff_w).1])
  have hexp_w_hi : Real.exp (2 * w) ≤ Real.exp 1 * Real.exp (2 * u) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdiff_w).2])
  have hexp_u_lo : (2 * (n : ℝ) + 1) / (C_1 * u) ≤ Real.exp (2 * u) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left (hL1_hi u (by linarith)) (by linarith : 0 ≤ u)
    linarith
  have hexp_u_hi : Real.exp (2 * u) ≤ 4 * (2 * (n : ℝ) + 1) / (c_lo * u) := by
    rw [le_div_iff₀ (by positivity)]
    have he2 : (1 / 2 : ℝ) * Real.exp (2 * u) ≤ Real.exp (2 * u) - 1 := by
      have h1 := Real.exp_le_exp.mpr (show (2 : ℝ) ≤ 2 * u by linarith)
      have h2 := Real.add_one_le_exp (2 : ℝ); linarith
    have h1' : (c_lo / 4) * Real.exp (2 * u) ≤ -deriv L u := by
      have h1 := hL1_lo u (by linarith)
      have hmul := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ c_lo / 2)
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1' (by linarith : 0 ≤ u)
    linarith
  have hw_sq : Real.exp y = w ^ 2 := by dsimp only [w]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hw_sq]
  have hL1w := hL1_np w hw_pos.le
  have hL1w_hi := hL1_hi w hw_pos.le
  have hL2w_lo := hL2_lo w hw_pos.le
  have hL2w_hi := hL2_hi w hw_pos.le
  constructor
  · have hw_lo : u / 2 ≤ w := by rw [hw_eq]; nlinarith
    have hterm1 : 0 ≤ -(1 / 4 : ℝ) * w * deriv L w := by nlinarith
    have hc1 : c_lo * (Real.exp (-1) * Real.exp (2 * u)) ≤ -iteratedDeriv 2 L w :=
      le_trans (mul_le_mul_of_nonneg_left hexp_w_lo hc_lo.le) hL2w_lo
    have hsq : (u / 2) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by linarith) hw_lo 2
    have hterm2_a : (1 / 4 : ℝ) * (u / 2) ^ 2 * (c_lo * (Real.exp (-1) * Real.exp (2 * u))) ≤
        (1 / 4 : ℝ) * w ^ 2 * (-iteratedDeriv 2 L w) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hc1 (by positivity) (by positivity)
    have h3 : (2 * (n : ℝ)) / (C_1 * u) ≤ Real.exp (2 * u) :=
      le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) hexp_u_lo
    have h4 : (1 / 4 : ℝ) * (u / 2) ^ 2 * (c_lo * (Real.exp (-1) * ((2 * (n : ℝ)) / (C_1 * u)))) = Kn := by
      dsimp only [Kn]; field_simp [hC1.ne', (by linarith : u ≠ 0)]; ring
    have hterm2_b : Kn ≤ (1 / 4 : ℝ) * (u / 2) ^ 2 * (c_lo * (Real.exp (-1) * Real.exp (2 * u))) := by
      rw [← h4]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) hc_lo.le) (by positivity)
    linarith
  · have hw_hi : w ≤ 2 * u := by rw [hw_eq]; nlinarith
    have hw_sq_hi : w ^ 2 ≤ 4 * u ^ 2 := by nlinarith
    have h1 : -(1 / 4 : ℝ) * w * deriv L w ≤ (1 / 2 : ℝ) * u * (C_1 * Real.exp (2 * w)) := by
      have ha : (1 / 4 : ℝ) * w * (-deriv L w) ≤ (1 / 4 : ℝ) * (2 * u) * (C_1 * Real.exp (2 * w)) :=
        mul_le_mul (by linarith) hL1w_hi (by linarith) (by linarith)
      linarith
    have h2 : -(1 / 4 : ℝ) * w ^ 2 * iteratedDeriv 2 L w ≤ u ^ 2 * (C_hi * Real.exp (2 * w)) := by
      have ha : (1 / 4 : ℝ) * w ^ 2 * (-iteratedDeriv 2 L w) ≤ (1 / 4 : ℝ) * (4 * u ^ 2) * (C_hi * Real.exp (2 * w)) :=
        mul_le_mul (by linarith) hL2w_hi (le_trans (by positivity) hL2w_lo) (by positivity)
      linarith
    have h3 : ((1 / 2 : ℝ) * u * C_1 + u ^ 2 * C_hi) * Real.exp (2 * w) ≤
        (C_1 + C_hi) * u ^ 2 * (Real.exp 1 * Real.exp (2 * u)) := by
      have hu_sq : u ≤ u ^ 2 := by nlinarith
      have hcoef : (1 / 2 : ℝ) * u * C_1 + u ^ 2 * C_hi ≤ (C_1 + C_hi) * u ^ 2 := by nlinarith
      exact mul_le_mul hcoef hexp_w_hi (Real.exp_pos _).le (by positivity)
    have h2n1 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
    have hexp_u' : Real.exp (2 * u) ≤ 12 * (n : ℝ) / (c_lo * u) :=
      hexp_u_hi.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have h5 : (C_1 + C_hi) * u ^ 2 * (Real.exp 1 * (12 * (n : ℝ) / (c_lo * u))) = Mn := by
      dsimp only [Mn]; field_simp [hc_lo.ne', (by linarith : u ≠ 0)]
    have h4 : (C_1 + C_hi) * u ^ 2 * (Real.exp 1 * Real.exp (2 * u)) ≤ Mn := by
      rw [← h5]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_u' (Real.exp_pos _).le) (by positivity)
    linarith

/-- Window quadratic sandwiches, global outer exponential decay, and `Z_n` lower bound. -/
private theorem logConcave_weight_sandwiches {L : ℝ → ℝ} {c_lo C_1 C_hi u : ℝ} {n : ℕ}
    (hc_lo : 0 < c_lo) (hC1 : 0 < C_1) (hChi : 0 < C_hi) (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hd1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt L (deriv L t) t)
    (hd2 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (deriv L) (iteratedDeriv 2 L t) t)
    (hL1_np : ∀ t : ℝ, 0 ≤ t → deriv L t ≤ 0)
    (hL1_lo : ∀ t : ℝ, 0 ≤ t → (c_lo / 2) * (Real.exp (2 * t) - 1) ≤ -deriv L t)
    (hL1_hi : ∀ t : ℝ, 0 ≤ t → -deriv L t ≤ C_1 * Real.exp (2 * t))
    (hL2_lo : ∀ t : ℝ, 0 ≤ t → c_lo * Real.exp (2 * t) ≤ -iteratedDeriv 2 L t)
    (hL2_hi : ∀ t : ℝ, 0 ≤ t → -iteratedDeriv 2 L t ≤ C_hi * Real.exp (2 * t))
    (hmode : -u * deriv L u = 2 * (n : ℝ) + 1)
    (hwin : 1 / Real.sqrt ((12 * (C_1 + C_hi) * Real.exp 1 / c_lo) * (n : ℝ) * u) ≤ 1 / (2 * u))
    (hW_int : Integrable (fun t : ℝ =>
      Real.exp (-(((-((n : ℝ) + 1 / 2) * (2 * Real.log u + t) - L (Real.exp ((2 * Real.log u + t) / 2))) -
        (-((n : ℝ) + 1 / 2) * (2 * Real.log u) - L (Real.exp ((2 * Real.log u) / 2)))))))) :
    let yn := 2 * Real.log u
    let V : ℝ → ℝ := fun y => -((n : ℝ) + 1 / 2) * y - L (Real.exp (y / 2))
    let W : ℝ → ℝ := fun t => Real.exp (-(V (yn + t) - V yn))
    let δ := 1 / (2 * u)
    let Kn := (c_lo * Real.exp (-1) / (8 * C_1)) * (n : ℝ) * u
    let Mn := (12 * (C_1 + C_hi) * Real.exp 1 / c_lo) * (n : ℝ) * u
    (∀ t : ℝ, |t| ≤ δ → W t ≤ Real.exp (-(Kn * t ^ 2 / 2))) ∧
    (∀ t : ℝ, δ ≤ |t| → W t ≤ Real.exp (-((1 / 4 : ℝ) * Kn * δ ^ 2 + (1 / 4 : ℝ) * Kn * δ * |t|))) ∧
    2 * Real.exp (-1 / 2) / Real.sqrt Mn ≤ ∫ t : ℝ, W t := by
  dsimp only
  set yn := 2 * Real.log u
  let V : ℝ → ℝ := fun y => -((n : ℝ) + 1 / 2) * y - L (Real.exp (y / 2))
  let V' : ℝ → ℝ := fun y => -((n : ℝ) + 1 / 2) - (1 / 2 : ℝ) * Real.exp (y / 2) * deriv L (Real.exp (y / 2))
  let V'' : ℝ → ℝ := fun y => -(1 / 4 : ℝ) * Real.exp (y / 2) * deriv L (Real.exp (y / 2)) -
    (1 / 4 : ℝ) * Real.exp y * iteratedDeriv 2 L (Real.exp (y / 2))
  let W : ℝ → ℝ := fun t => Real.exp (-(V (yn + t) - V yn))
  set δ := 1 / (2 * u)
  set Kn := (c_lo * Real.exp (-1) / (8 * C_1)) * (n : ℝ) * u
  set Mn := (12 * (C_1 + C_hi) * Real.exp 1 / c_lo) * (n : ℝ) * u
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ_pos : 0 < δ := by positivity
  have hKn_pos : 0 < Kn := by positivity
  have hMn_pos : 0 < Mn := by positivity
  have hV_d : ∀ y : ℝ, HasDerivAt V (V' y) y ∧ HasDerivAt V' (V'' y) y := fun y => by
    have he : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) ((1 / 2 : ℝ) * Real.exp (y / 2)) y := by
      have hl : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) y := by simpa using (hasDerivAt_id y).div_const 2
      exact hl.exp.congr_deriv (by ring)
    have hL1c := (hd1 (Real.exp (y / 2)) (Real.exp_pos _).le).comp y he
    have hL2c := (hd2 (Real.exp (y / 2)) (Real.exp_pos _).le).comp y he
    refine ⟨(((hasDerivAt_id y).const_mul (-((n : ℝ) + 1 / 2))).sub hL1c).congr_deriv (by dsimp only [V']; ring), ?_⟩
    have hmul := (he.const_mul (1 / 2 : ℝ)).mul hL2c
    refine (hmul.const_sub (-((n : ℝ) + 1 / 2))).congr_deriv ?_
    have hsq : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [V'']; simp only [Function.comp_apply]; rw [← hsq]; ring
  have hV'_zero : V' yn = 0 := by
    dsimp only [V', yn]
    rw [show 2 * Real.log u / 2 = Real.log u by ring, Real.exp_log (by linarith)]; linarith
  have hcurv : ∀ y ∈ Set.Icc (yn - δ) (yn + δ), Kn ≤ V'' y ∧ V'' y ≤ Mn := fun y hy =>
    logConcave_window_curv_sandwich hc_lo hC1 hChi hn hu1 hL1_np hL1_lo hL1_hi hL2_lo hL2_hi hmode hy
  have hR_sand : ∀ t : ℝ, 0 ≤ t → t ≤ δ →
      (Kn / 2) * t ^ 2 ≤ V (yn + t) - V yn ∧ V (yn + t) - V yn ≤ (Mn / 2) * t ^ 2 := fun t ht0 htδ => by
    have h := convex_quad_sandwich_right (a := yn) (b := yn + t) (K := Kn) (M := Mn)
      (by linarith) (fun s _ => (hV_d s).1) (fun s _ => (hV_d s).2) hV'_zero
      (fun s hs => (hcurv s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1)
      (fun s hs => (hcurv s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2)
    rw [add_sub_cancel_left] at h; exact h.2
  have hL_sand : ∀ t : ℝ, -δ ≤ t → t ≤ 0 →
      (Kn / 2) * t ^ 2 ≤ V (yn + t) - V yn ∧ V (yn + t) - V yn ≤ (Mn / 2) * t ^ 2 := fun t htδ ht0 => by
    have h := convex_quad_sandwich_left (a := yn + t) (b := yn) (K := Kn) (M := Mn)
      (by linarith) (fun s _ => (hV_d s).1) (fun s _ => (hV_d s).2) hV'_zero
      (fun s hs => (hcurv s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1)
      (fun s hs => (hcurv s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2)
    rw [show (yn - (yn + t)) ^ 2 = t ^ 2 by ring] at h; exact h.2
  have hV'_mono : Monotone V' := monotone_of_deriv_nonneg (fun y => (hV_d y).2.differentiableAt) fun y => by
    rw [(hV_d y).2.deriv]; dsimp only [V'']
    have h1 := hL1_np (Real.exp (y / 2)) (Real.exp_pos _).le
    have h2 := hL2_lo (Real.exp (y / 2)) (Real.exp_pos _).le
    have h3 : 0 ≤ -(1 / 4 : ℝ) * Real.exp (y / 2) * deriv L (Real.exp (y / 2)) := by nlinarith [Real.exp_pos (y / 2)]
    have h4 : 0 ≤ -(1 / 4 : ℝ) * Real.exp y * iteratedDeriv 2 L (Real.exp (y / 2)) := by
      have hpos_rhs : 0 ≤ c_lo * Real.exp (2 * Real.exp (y / 2)) := by positivity
      have hneg : 0 ≤ -iteratedDeriv 2 L (Real.exp (y / 2)) := hpos_rhs.trans h2
      have hmul := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Real.exp_pos y).le) hneg
      linarith
    linarith
  have hR_edge := convex_quad_sandwich_right (a := yn) (b := yn + δ) (K := Kn) (M := Mn)
    (by linarith) (fun s _ => (hV_d s).1) (fun s _ => (hV_d s).2) hV'_zero
    (fun s hs => (hcurv s ⟨by linarith [hs.1], hs.2⟩).1)
    (fun s hs => (hcurv s ⟨by linarith [hs.1], hs.2⟩).2)
  rw [add_sub_cancel_left] at hR_edge
  have hL_edge := convex_quad_sandwich_left (a := yn - δ) (b := yn) (K := Kn) (M := Mn)
    (by linarith) (fun s _ => (hV_d s).1) (fun s _ => (hV_d s).2) hV'_zero
    (fun s hs => (hcurv s ⟨hs.1, by linarith [hs.2]⟩).1)
    (fun s hs => (hcurv s ⟨hs.1, by linarith [hs.2]⟩).2)
  rw [show yn - (yn - δ) = δ by ring] at hL_edge
  refine ⟨fun t hin => ?_, fun t hout => ?_, ?_⟩
  · change Real.exp (-(V (yn + t) - V yn)) ≤ _
    refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt 0 t with ht0 | ht0
    · have := (hR_sand t ht0 ((abs_le.mp hin).2)).1; linarith
    · have := (hL_sand t ((abs_le.mp hin).1) ht0.le).1; linarith
  · change Real.exp (-(V (yn + t) - V yn)) ≤ _
    refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hout ⊢
      have hd_R : ∀ s : ℝ, HasDerivAt (fun x => V x - Kn * δ * x) (V' s - Kn * δ) s := fun s =>
        ((hV_d s).1.sub ((hasDerivAt_id s).const_mul (Kn * δ))).congr_deriv (by ring)
      have hmono_R : MonotoneOn (fun y => V y - Kn * δ * y) (Set.Ici (yn + δ)) :=
        monotoneOn_of_deriv_nonneg (convex_Ici _)
          (continuousOn_of_forall_continuousAt fun s _ => (hd_R s).continuousAt)
          (fun s _ => (hd_R s).differentiableAt.differentiableWithinAt)
          fun s hs => by
            rw [(hd_R s).deriv]; linarith [hV'_mono (le_of_lt (by simpa [interior_Ici] using hs)), hR_edge.1]
      have hstep := hmono_R le_rfl (show yn + δ ≤ yn + t by linarith) (by linarith)
      dsimp only at hstep
      have hgap : (Kn / 2) * δ ^ 2 + Kn * δ * (t - δ) ≤ V (yn + t) - V yn := by linarith [hR_edge.2.1]
      have hdiff : (Kn / 2) * δ ^ 2 + Kn * δ * (t - δ) - (1 / 4 * Kn * δ ^ 2 + 1 / 4 * Kn * δ * t) =
          (3 / 4) * (Kn * δ) * (t - δ) := by ring
      have hpos : 0 ≤ (3 / 4 : ℝ) * (Kn * δ) * (t - δ) := mul_nonneg (by positivity) (sub_nonneg.mpr hout)
      linarith
    · rw [abs_of_neg ht0] at hout ⊢
      have hd_L : ∀ s : ℝ, HasDerivAt (fun x => V x + Kn * δ * x) (V' s + Kn * δ) s := fun s =>
        ((hV_d s).1.add ((hasDerivAt_id s).const_mul (Kn * δ))).congr_deriv (by ring)
      have hanti_L : AntitoneOn (fun y => V y + Kn * δ * y) (Set.Iic (yn - δ)) :=
        antitoneOn_of_deriv_nonpos (convex_Iic _)
          (continuousOn_of_forall_continuousAt fun s _ => (hd_L s).continuousAt)
          (fun s _ => (hd_L s).differentiableAt.differentiableWithinAt)
          fun s hs => by
            rw [(hd_L s).deriv]; linarith [hV'_mono (le_of_lt (by simpa [interior_Iic] using hs)), hL_edge.1]
      have hstep := hanti_L (show yn + t ≤ yn - δ by linarith) le_rfl (by linarith)
      dsimp only at hstep
      have hgap : (Kn / 2) * δ ^ 2 + Kn * δ * (-t - δ) ≤ V (yn + t) - V yn := by linarith [hL_edge.2.1]
      have hdiff : (Kn / 2) * δ ^ 2 + Kn * δ * (-t - δ) - (1 / 4 * Kn * δ ^ 2 + 1 / 4 * Kn * δ * (-t)) =
          (3 / 4) * (Kn * δ) * (-t - δ) := by ring
      have hpos : 0 ≤ (3 / 4 : ℝ) * (Kn * δ) * (-t - δ) := mul_nonneg (by positivity) (sub_nonneg.mpr hout)
      linarith
  · set ρ := 1 / Real.sqrt Mn
    have hρ_pos : 0 < ρ := by positivity
    have hconst_le : ∀ t ∈ Set.Icc (-ρ) ρ, Real.exp (-1 / 2) ≤ W t := fun t ht => by
      dsimp only [W]; refine Real.exp_le_exp.mpr ?_
      have hV_ub : V (yn + t) - V yn ≤ (Mn / 2) * t ^ 2 := by
        rcases le_or_gt 0 t with ht0 | ht0
        · exact (hR_sand t ht0 (ht.2.trans hwin)).2
        · exact (hL_sand t (by linarith [ht.1, hwin]) ht0.le).2
      have ht2 : t ^ 2 ≤ 1 / Mn := by
        have hsq := pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
        rw [sq_abs] at hsq; simpa [ρ, div_pow, Real.sq_sqrt hMn_pos.le] using hsq
      have hmul : (Mn / 2) * t ^ 2 ≤ 1 / 2 := by
        calc (Mn / 2) * t ^ 2 ≤ (Mn / 2) * (1 / Mn) := mul_le_mul_of_nonneg_left ht2 (by positivity)
          _ = 1 / 2 := by field_simp [hMn_pos.ne']
      linarith
    calc 2 * Real.exp (-1 / 2) / Real.sqrt Mn
        = (ρ - -ρ) * Real.exp (-1 / 2) := by dsimp only [ρ]; ring
      _ = ∫ _t in Set.Icc (-ρ) ρ, Real.exp (-1 / 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      _ ≤ ∫ t in Set.Icc (-ρ) ρ, W t :=
          setIntegral_mono_on (integrableOn_const (by simp)) hW_int.integrableOn measurableSet_Icc hconst_le
      _ ≤ ∫ t : ℝ, W t := setIntegral_le_integral hW_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)

/-- Single-`n` scaled moment concentration inequality feeding `squeeze_zero_norm'`. -/
private theorem logConcave_single_n_moment_bound {L : ℝ → ℝ} {c_lo C_1 C_hi u : ℝ} {n r k : ℕ}
    (hc_lo : 0 < c_lo) (hC1 : 0 < C_1) (hChi : 0 < C_hi) (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hd1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt L (deriv L t) t)
    (hd2 : ∀ t : ℝ, 0 ≤ t → HasDerivAt (deriv L) (iteratedDeriv 2 L t) t)
    (hL1_np : ∀ t : ℝ, 0 ≤ t → deriv L t ≤ 0)
    (hL1_lo : ∀ t : ℝ, 0 ≤ t → (c_lo / 2) * (Real.exp (2 * t) - 1) ≤ -deriv L t)
    (hL1_hi : ∀ t : ℝ, 0 ≤ t → -deriv L t ≤ C_1 * Real.exp (2 * t))
    (hL2_lo : ∀ t : ℝ, 0 ≤ t → c_lo * Real.exp (2 * t) ≤ -iteratedDeriv 2 L t)
    (hL2_hi : ∀ t : ℝ, 0 ≤ t → -iteratedDeriv 2 L t ≤ C_hi * Real.exp (2 * t))
    (hmode : -u * deriv L u = 2 * (n : ℝ) + 1)
    (hnk : (4 : ℝ) * ((k : ℝ) + 1) ≤ ((c_lo * Real.exp (-1) / (8 * C_1)) / 2) * (n : ℝ))
    (hwin : 1 / Real.sqrt ((12 * (C_1 + C_hi) * Real.exp 1 / c_lo) * (n : ℝ) * u) ≤ 1 / (2 * u))
    (hW_int : Integrable (fun t : ℝ =>
      Real.exp (-(((-((n : ℝ) + 1 / 2) * (2 * Real.log u + t) - L (Real.exp ((2 * Real.log u + t) / 2))) -
        (-((n : ℝ) + 1 / 2) * (2 * Real.log u) - L (Real.exp ((2 * Real.log u) / 2))))))))
    (hpow_int : Integrable (fun t : ℝ => |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) *
      Real.exp (-(((-((n : ℝ) + 1 / 2) * (2 * Real.log u + t) - L (Real.exp ((2 * Real.log u + t) / 2))) -
        (-((n : ℝ) + 1 / 2) * (2 * Real.log u) - L (Real.exp ((2 * Real.log u) / 2)))))))) :
    let c_K := c_lo * Real.exp (-1) / (8 * C_1)
    let C_M := 12 * (C_1 + C_hi) * Real.exp 1 / c_lo
    let C_u := Real.sqrt (6 / c_lo)
    let C_in := (Real.exp ((k : ℝ) / 2 + 1 / 2) * (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) * Real.sqrt C_M) /
      (2 * Real.exp (-1 / 2) * (Real.sqrt c_K) ^ (r + 1))
    let C_out := ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) * Real.sqrt (C_M * C_u)) / (2 * Real.exp (-1 / 2))
    let c_tail := c_K / (16 * C_u)
    let W : ℝ → ℝ := fun t =>
      Real.exp (-(((-((n : ℝ) + 1 / 2) * (2 * Real.log u + t) - L (Real.exp ((2 * Real.log u + t) / 2))) -
        (-((n : ℝ) + 1 / 2) * (2 * Real.log u) - L (Real.exp ((2 * Real.log u) / 2))))))
    ‖(n : ℝ) ^ ((r : ℝ) / 2) * ((∫ t : ℝ, |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W t) / (∫ t : ℝ, W t))‖ ≤
      C_in / (Real.sqrt u) ^ r + C_out * (n : ℝ) ^ (((r : ℝ) + 3 / 2) / 2) * Real.exp (-c_tail * Real.sqrt (n : ℝ)) := by
  dsimp only
  set c_K := c_lo * Real.exp (-1) / (8 * C_1)
  set C_M := 12 * (C_1 + C_hi) * Real.exp 1 / c_lo
  set C_u := Real.sqrt (6 / c_lo)
  set C_in := (Real.exp ((k : ℝ) / 2 + 1 / 2) * (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) * Real.sqrt C_M) /
    (2 * Real.exp (-1 / 2) * (Real.sqrt c_K) ^ (r + 1))
  set C_out := ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) * Real.sqrt (C_M * C_u)) / (2 * Real.exp (-1 / 2))
  set c_tail := c_K / (16 * C_u)
  let W : ℝ → ℝ := fun t =>
    Real.exp (-(((-((n : ℝ) + 1 / 2) * (2 * Real.log u + t) - L (Real.exp ((2 * Real.log u + t) / 2))) -
      (-((n : ℝ) + 1 / 2) * (2 * Real.log u) - L (Real.exp ((2 * Real.log u) / 2))))))
  have hcK_pos : 0 < c_K := by positivity
  have hCM_pos : 0 < C_M := by positivity
  have hCu_pos : 0 < C_u := Real.sqrt_pos.mpr (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set δ := 1 / (2 * u); set Kn := c_K * (n : ℝ) * u; set Mn := C_M * (n : ℝ) * u
  have hKn_pos : 0 < Kn := by positivity
  have hMn_pos : 0 < Mn := by positivity
  have ⟨hW_in_bd, hW_out_bd, hZ_lo⟩ := logConcave_weight_sandwiches hc_lo hC1 hChi hn hu1 hd1 hd2
    hL1_np hL1_lo hL1_hi hL2_lo hL2_hi hmode hwin hW_int
  have hZ_pos : 0 < ∫ t : ℝ, W t := lt_of_lt_of_le (by positivity) hZ_lo
  have hu_ub : u ≤ C_u * Real.sqrt (n : ℝ) := mode_le_sqrt_n hc_lo hn hu1 hL1_lo hmode
  have hKnδ : Kn * δ = (c_K / 2) * (n : ℝ) := by dsimp only [Kn, δ]; field_simp [(by linarith : u ≠ 0)]
  have hKnδ2 : c_tail * Real.sqrt (n : ℝ) ≤ (1 / 4 : ℝ) * Kn * δ ^ 2 := by
    have h1 : (1 / 4 : ℝ) * Kn * δ ^ 2 = c_K * (n : ℝ) / (16 * u) := by
      dsimp only [Kn, δ]; field_simp [(by linarith : u ≠ 0)]; ring
    rw [h1]
    have h2 : c_K * (n : ℝ) / (16 * (C_u * Real.sqrt (n : ℝ))) ≤ c_K * (n : ℝ) / (16 * u) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    refine le_trans ?_ h2
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    dsimp only [c_tail]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : c_K * Real.sqrt (n : ℝ) * (16 * (C_u * Real.sqrt (n : ℝ))) =
        c_K * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (16 * C_u) := by ring
    rw [hmul, hsqn]
  have hpt_split : ∀ t : ℝ, |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W t ≤
      Real.exp ((k : ℝ) / 2) * (|t| ^ r * Real.exp (-(Kn * t ^ 2 / 2))) +
      Real.exp (-c_tail * Real.sqrt (n : ℝ)) * (|t| ^ r * Real.exp (-(1 : ℝ) * |t|)) := fun t => by
    by_cases hin : |t| ≤ δ
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have hmax_le : Real.exp (max ((k : ℝ) * t) 0) ≤ Real.exp ((k : ℝ) / 2) := by
        refine Real.exp_le_exp.mpr (max_le ?_ (by positivity))
        have hδ2 : δ ≤ 1 / 2 := by dsimp only [δ]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        nlinarith [(abs_le.mp hin).2]
      calc |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W t
          ≤ |t| ^ r * Real.exp ((k : ℝ) / 2) * Real.exp (-(Kn * t ^ 2 / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (pow_nonneg (abs_nonneg t) r)) (hW_in_bd t hin)
              (Real.exp_pos _).le (by positivity)
        _ = Real.exp ((k : ℝ) / 2) * (|t| ^ r * Real.exp (-(Kn * t ^ 2 / 2))) := by ring
    · push Not at hin
      refine le_add_of_nonneg_of_le (by positivity) ?_
      have hWo := hW_out_bd t hin.le
      have hslope_k : (k : ℝ) + 1 ≤ (1 / 4 : ℝ) * Kn * δ := by rw [mul_assoc, hKnδ]; linarith
      have hexp_comb : Real.exp (max ((k : ℝ) * t) 0) * W t ≤
          Real.exp (-c_tail * Real.sqrt (n : ℝ)) * Real.exp (-(1 : ℝ) * |t|) := by
        refine (mul_le_mul_of_nonneg_left hWo (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmk : max ((k : ℝ) * t) 0 ≤ (k : ℝ) * |t| :=
          max_le (mul_le_mul_of_nonneg_left (le_abs_self t) (Nat.cast_nonneg k)) (by positivity)
        have hmul_abs : ((k : ℝ) + 1) * |t| ≤ ((1 / 4 : ℝ) * Kn * δ) * |t| :=
          mul_le_mul_of_nonneg_right hslope_k (abs_nonneg t)
        linarith
      calc |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W t
          = |t| ^ r * (Real.exp (max ((k : ℝ) * t) 0) * W t) := by ring
        _ ≤ |t| ^ r * (Real.exp (-c_tail * Real.sqrt (n : ℝ)) * Real.exp (-(1 : ℝ) * |t|)) :=
            mul_le_mul_of_nonneg_left hexp_comb (pow_nonneg (abs_nonneg t) r)
        _ = Real.exp (-c_tail * Real.sqrt (n : ℝ)) * (|t| ^ r * Real.exp (-(1 : ℝ) * |t|)) := by ring
  have ⟨hg_int, hg_bd⟩ := integral_abs_pow_exp_neg_sq_le r hKn_pos
  have ⟨_, _, ho_int, ho_bd⟩ := integrable_and_integral_abs_pow_exp_neg r zero_lt_one
  have hnum_le : (∫ t : ℝ, |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W t) ≤
      Real.exp ((k : ℝ) / 2 + 1 / 2) * (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (Real.sqrt Kn) ^ (r + 1) +
      Real.exp (-c_tail * Real.sqrt (n : ℝ)) * ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ)) := by
    have h1 := integral_mono hpow_int ((hg_int.const_mul _).add (ho_int.const_mul _)) hpt_split
    change (∫ t : ℝ, |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W t) ≤
      ∫ t : ℝ, (Real.exp ((k : ℝ) / 2) * (|t| ^ r * Real.exp (-(Kn * t ^ 2 / 2))) +
        Real.exp (-c_tail * Real.sqrt (n : ℝ)) * (|t| ^ r * Real.exp (-(1 : ℝ) * |t|))) at h1
    rw [integral_add (hg_int.const_mul _) (ho_int.const_mul _), integral_const_mul, integral_const_mul] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · calc Real.exp ((k : ℝ) / 2) * ∫ t : ℝ, |t| ^ r * Real.exp (-(Kn * t ^ 2 / 2))
          ≤ Real.exp ((k : ℝ) / 2) * (Real.exp (1 / 2) * (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (Real.sqrt Kn) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left hg_bd (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) / 2 + 1 / 2) * (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (Real.sqrt Kn) ^ (r + 1) := by
            rw [Real.exp_add]; ring
    · simpa [one_pow, div_one] using mul_le_mul_of_nonneg_left ho_bd (Real.exp_pos _).le
  have hnum_nn : 0 ≤ ∫ t : ℝ, |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W t :=
    integral_nonneg fun t => mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) r) (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (div_nonneg hnum_nn hZ_pos.le))]
  have hdiv_le : (∫ t : ℝ, |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W t) / (∫ t : ℝ, W t) ≤
      (Real.exp ((k : ℝ) / 2 + 1 / 2) * (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (Real.sqrt Kn) ^ (r + 1) +
        Real.exp (-c_tail * Real.sqrt (n : ℝ)) * ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ))) /
        (2 * Real.exp (-1 / 2) / Real.sqrt Mn) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hZ_lo
  have hstep := mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg hn_pos.le ((r : ℝ) / 2))
  rw [add_div, mul_add] at hstep
  refine hstep.trans (add_le_add ?_ ?_)
  · have hsKn : Real.sqrt Kn = Real.sqrt c_K * Real.sqrt (n : ℝ) * Real.sqrt u := by
      dsimp only [Kn]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hcK_pos.le]
    have hsMn : Real.sqrt Mn = Real.sqrt C_M * Real.sqrt (n : ℝ) * Real.sqrt u := by
      dsimp only [Mn]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCM_pos.le]
    have hnr : (n : ℝ) ^ ((r : ℝ) / 2) = (Real.sqrt (n : ℝ)) ^ r := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [hnr, hsKn, hsMn, mul_pow, mul_pow, pow_succ (Real.sqrt (n : ℝ)), pow_succ (Real.sqrt u)]
    dsimp only [C_in]
    have h1 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have h2 : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have h3 : Real.sqrt c_K ≠ 0 := (Real.sqrt_pos.mpr hcK_pos).ne'
    have h4 : Real.exp (-1 / 2) ≠ 0 := (Real.exp_pos _).ne'
    have h5 : (Real.sqrt (n : ℝ)) ^ r ≠ 0 := pow_ne_zero r h1
    have h6 : (Real.sqrt u) ^ r ≠ 0 := pow_ne_zero r h2
    have h7 : (Real.sqrt c_K) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) h3
    exact le_of_eq (by field_simp [h1, h2, h3, h4, h5, h6, h7])
  · have hMn_le : Real.sqrt Mn ≤ Real.sqrt (C_M * C_u) * (n : ℝ) ^ ((3 / 4 : ℝ)) := by
      have h1 : Mn ≤ (C_M * C_u) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        dsimp only [Mn]
        have hmul := mul_le_mul_of_nonneg_left hu_ub (by positivity : 0 ≤ C_M * (n : ℝ))
        linarith
      have h2 : Real.sqrt Mn ≤ Real.sqrt (C_M * C_u) * Real.sqrt ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt ((n : ℝ) * Real.sqrt (n : ℝ)) = (n : ℝ) ^ ((3 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          show (n : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ)) = (n : ℝ) ^ ((3 / 2 : ℝ)) by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; norm_num,
          ← Real.rpow_mul hn_pos.le]; norm_num
      rwa [h3] at h2
    have hpow_comb : (n : ℝ) ^ ((r : ℝ) / 2) * (n : ℝ) ^ ((3 / 4 : ℝ)) = (n : ℝ) ^ (((r : ℝ) + 3 / 2) / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hrew : (n : ℝ) ^ ((r : ℝ) / 2) *
        (Real.exp (-c_tail * Real.sqrt (n : ℝ)) * ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ)) /
          (2 * Real.exp (-1 / 2) / Real.sqrt Mn)) =
        ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (2 * Real.exp (-1 / 2))) *
          ((n : ℝ) ^ ((r : ℝ) / 2) * Real.sqrt Mn) * Real.exp (-c_tail * Real.sqrt (n : ℝ)) := by
      field_simp [(Real.exp_pos (-1 / 2)).ne', (Real.sqrt_pos.mpr hMn_pos).ne']
    rw [hrew]
    calc ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (2 * Real.exp (-1 / 2))) *
          ((n : ℝ) ^ ((r : ℝ) / 2) * Real.sqrt Mn) * Real.exp (-c_tail * Real.sqrt (n : ℝ))
        ≤ ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) / (2 * Real.exp (-1 / 2))) *
          ((n : ℝ) ^ ((r : ℝ) / 2) * (Real.sqrt (C_M * C_u) * (n : ℝ) ^ ((3 / 4 : ℝ)))) *
            Real.exp (-c_tail * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMn_le (Real.rpow_nonneg hn_pos.le _)) (by positivity)) (Real.exp_pos _).le
      _ = C_out * (n : ℝ) ^ (((r : ℝ) + 3 / 2) / 2) * Real.exp (-c_tail * Real.sqrt (n : ℝ)) := by
          dsimp only [C_out]; rw [← hpow_comb]; ring

/-- **`GRH19b.2a` (Universal Log-Concave Exponential-Curvature Kernel Moment-Expansion Data):**
    Produces the explicit GORZ Gaussian moment-ratio expansion `(B, a, rem)` for ANY strictly
    positive `C²` kernel `Φ : ℝ → ℝ` on `[0, ∞)` satisfying the two-sided exponential curvature
    sandwich, usable directly both by `logConcave_expCurvature_kernel_gorz` and by `GRH20`'s
    `4^{-n}` tail-gluing perturbation engine. -/
theorem logConcave_expCurvature_kernel_gorz_data {Φ : ℝ → ℝ} {c_lo C_1 C_hi : ℝ}
    (hc_lo : 0 < c_lo) (hC1 : 0 < C_1) (hChi : 0 < C_hi)
    (hpos : ∀ u : ℝ, 0 ≤ u → 0 < Φ u)
    (hd1 : ∀ u : ℝ, 0 ≤ u → HasDerivAt (fun t => Real.log (Φ t)) (deriv (fun t => Real.log (Φ t)) u) u)
    (hd2 : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) u) u)
    (hL1_0 : deriv (fun t => Real.log (Φ t)) 0 = 0)
    (hL1_np : ∀ u : ℝ, 0 ≤ u → deriv (fun t => Real.log (Φ t)) u ≤ 0)
    (hL2_lo : ∀ u : ℝ, 0 ≤ u → c_lo * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) u)
    (hL1_hi : ∀ u : ℝ, 0 ≤ u → -deriv (fun t => Real.log (Φ t)) u ≤ C_1 * Real.exp (2 * u))
    (hL2_hi : ∀ u : ℝ, 0 ≤ u → -iteratedDeriv 2 (fun t => Real.log (Φ t)) u ≤ C_hi * Real.exp (2 * u)) :
    let M : ℕ → ℝ := fun n => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u
    ∀ d : ℕ, 1 ≤ d → ∃ (B : ℕ → ℝ) (a rem : ℕ → ℕ → ℝ),
      (∀ n : ℕ, 0 < M n) ∧
      (∀ n : ℕ, 0 < B n) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ d →
        M (n + k) / (M n * B n ^ k) = 1 + (∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r) + rem n k) ∧
      (∀ r ∈ Finset.Icc 1 d, Tendsto (fun n : ℕ => (n : ℝ) ^ ((r : ℝ) / 2) * a n r) atTop (𝓝 0)) ∧
      (∀ k : ℕ, k ≤ d → Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / 2) * rem n k) atTop (𝓝 0)) := by
  dsimp only
  let L : ℝ → ℝ := fun t => Real.log (Φ t)
  let M : ℕ → ℝ := fun n => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u
  obtain ⟨hL1_lo, hcov_int, uSeq, huSeq, huSeq_tendsto⟩ :=
    logConcave_kernel_cov_and_mode hc_lo hC1 hpos hd1 hd2 hL1_0 hL1_np hL2_lo hL1_hi
  intro d hd
  let B : ℕ → ℝ := fun n => (uSeq n) ^ 2
  have hB_pos : ∀ n : ℕ, 0 < B n := fun n => sq_pos_of_pos (huSeq n).1
  let ySeq : ℕ → ℝ := fun n => 2 * Real.log (uSeq n)
  let V : ℕ → ℝ → ℝ := fun n y => -((n : ℝ) + 1 / 2) * y - L (Real.exp (y / 2))
  let W : ℕ → ℝ → ℝ := fun n t => Real.exp (-(V n (ySeq n + t) - V n (ySeq n)))
  let Z : ℕ → ℝ := fun n => ∫ t : ℝ, W n t
  have hW_pos : ∀ n t, 0 < W n t := fun _ _ => Real.exp_pos _
  have hW_cont : ∀ n, Continuous (W n) := fun n => by
    refine Real.continuous_exp.comp (Continuous.neg (Continuous.sub ?_ continuous_const))
    dsimp only [V]
    refine (continuous_const.mul (continuous_const.add continuous_id)).sub ?_
    have hexp2 : Continuous (fun t : ℝ => Real.exp ((ySeq n + t) / 2)) :=
      Real.continuous_exp.comp ((continuous_const.add continuous_id).div_const 2)
    exact continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun s => Real.exp ((ySeq n + s) / 2)) (g := L)
        (hd1 (Real.exp ((ySeq n + t) / 2)) (Real.exp_pos _).le).continuousAt hexp2.continuousAt
  have hMk_eq : ∀ n k : ℕ,
      Integrable (fun t : ℝ => Real.exp ((k : ℝ) * t) * W n t) ∧
      M (n + k) = (1 / 2 : ℝ) * Real.exp (-V n (ySeq n)) * B n ^ k *
        ∫ t : ℝ, Real.exp ((k : ℝ) * t) * W n t := fun n k => by
    have ⟨hg_int, hcov, _⟩ := hcov_int (n + k)
    have hshift_int : Integrable (fun t : ℝ =>
        Real.exp ((((n + k : ℕ) : ℝ) + 1 / 2) * (ySeq n + t) + L (Real.exp ((ySeq n + t) / 2)))) :=
      hg_int.comp_add_left (ySeq n)
    have hpt_eq : ∀ t : ℝ,
        Real.exp ((((n + k : ℕ) : ℝ) + 1 / 2) * (ySeq n + t) + L (Real.exp ((ySeq n + t) / 2))) =
        (Real.exp (-V n (ySeq n)) * B n ^ k) * (Real.exp ((k : ℝ) * t) * W n t) := fun t => by
      have hBk : B n ^ k = Real.exp ((k : ℝ) * ySeq n) := by
        dsimp only [B, ySeq]
        rw [show (k : ℝ) * (2 * Real.log (uSeq n)) = ((2 * k : ℕ) : ℝ) * Real.log (uSeq n) by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_log (huSeq n).1, pow_mul]
      rw [hBk]; dsimp only [W, V]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have hint_k : Integrable (fun t : ℝ => Real.exp ((k : ℝ) * t) * W n t) := by
      have h1 := hshift_int.congr (Eventually.of_forall hpt_eq)
      have hne : Real.exp (-V n (ySeq n)) * B n ^ k ≠ 0 := (mul_pos (Real.exp_pos _) (pow_pos (hB_pos n) k)).ne'
      exact (h1.const_mul (Real.exp (-V n (ySeq n)) * B n ^ k)⁻¹).congr
        (Eventually.of_forall fun t => inv_mul_cancel_left₀ hne _)
    refine ⟨hint_k, ?_⟩
    dsimp only [M]; rw [hcov, ← MeasureTheory.integral_add_left_eq_self _ (ySeq n)]
    have heq : (∫ t : ℝ, Real.exp ((((n + k : ℕ) : ℝ) + 1 / 2) * (ySeq n + t) + L (Real.exp ((ySeq n + t) / 2)))) =
        (Real.exp (-V n (ySeq n)) * B n ^ k) * ∫ t : ℝ, Real.exp ((k : ℝ) * t) * W n t := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall hpt_eq)
    rw [heq]; ring
  have hZ_pos : ∀ n : ℕ, 0 < Z n := fun n => by
    have h0 := (hMk_eq n 0).2
    simp only [Nat.add_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] at h0
    have hMp : 0 < M n := (hcov_int n).2.2
    rw [h0] at hMp
    exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) (Real.exp_pos _))).mp hMp
  have hpow_int : ∀ n : ℕ, 1 ≤ n → ∀ r k : ℕ,
      Integrable (fun t : ℝ => |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W n t) := fun n hn r k => by
    have hWk1_int : Integrable (fun t : ℝ => Real.exp (((k + 1 : ℕ) : ℝ) * t) * W n t) := (hMk_eq n (k + 1)).1
    have hL_anti : AntitoneOn L (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (continuousOn_of_forall_continuousAt fun t ht => (hd1 t (Set.mem_Ici.mp ht)).continuousAt)
        (fun t ht => (hd1 t (le_of_lt (by simpa [interior_Ici] using ht))).differentiableAt.differentiableWithinAt)
        fun t ht => by rw [(hd1 t (le_of_lt (by simpa [interior_Ici] using ht))).deriv]; exact hL1_np t (le_of_lt (by simpa [interior_Ici] using ht))
    set C_L : ℝ := Real.exp (L 0 - L (uSeq n))
    have hdom_left : ∀ t : ℝ, t ≤ 0 → |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W n t ≤
        C_L * (|t| ^ r * Real.exp (-(1 / 2 : ℝ) * |t|)) := fun t ht => by
      have hmax0 : max ((k : ℝ) * t) 0 = 0 := max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) ht)
      rw [hmax0, Real.exp_zero, mul_one, abs_of_nonpos ht]
      have hW_le : W n t ≤ C_L * Real.exp (-(1 / 2 : ℝ) * (-t)) := by
        dsimp only [W, V, C_L]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hLe : L (Real.exp ((ySeq n + t) / 2)) ≤ L 0 := hL_anti le_rfl (Real.exp_pos _).le (Real.exp_pos _).le
        have hyu : Real.exp (ySeq n / 2) = uSeq n := by
          dsimp only [ySeq]; rw [show 2 * Real.log (uSeq n) / 2 = Real.log (uSeq n) by ring, Real.exp_log (huSeq n).1]
        rw [hyu]; have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; nlinarith
      calc (-t) ^ r * W n t ≤ (-t) ^ r * (C_L * Real.exp (-(1 / 2 : ℝ) * (-t))) :=
            mul_le_mul_of_nonneg_left hW_le (pow_nonneg (by linarith) r)
        _ = C_L * ((-t) ^ r * Real.exp (-(1 / 2 : ℝ) * (-t))) := by ring
    have hdom_right : ∀ t : ℝ, 0 ≤ t → |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W n t ≤
        (Nat.factorial r : ℝ) * (Real.exp (((k + 1 : ℕ) : ℝ) * t) * W n t) := fun t ht => by
      rw [abs_of_nonneg ht, max_eq_left (mul_nonneg (Nat.cast_nonneg k) ht)]
      have htr : t ^ r ≤ (Nat.factorial r : ℝ) * Real.exp t := by
        have h := pow_mul_exp_neg_le_fact r zero_lt_one ht
        rw [one_pow, div_one, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)] at h; exact h
      have hexp : Real.exp ((k : ℝ) * t) * Real.exp t = Real.exp (((k + 1 : ℕ) : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc t ^ r * Real.exp ((k : ℝ) * t) * W n t
          ≤ ((Nat.factorial r : ℝ) * Real.exp t) * Real.exp ((k : ℝ) * t) * W n t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htr (Real.exp_pos _).le) (hW_pos n t).le
        _ = (Nat.factorial r : ℝ) * (Real.exp ((k : ℝ) * t) * Real.exp t * W n t) := by ring
        _ = (Nat.factorial r : ℝ) * (Real.exp (((k + 1 : ℕ) : ℝ) * t) * W n t) := by rw [hexp]
    have hexp_r := (integrable_and_integral_abs_pow_exp_neg r (by norm_num : (0 : ℝ) < 1 / 2)).2.2.1
    refine ((hexp_r.const_mul C_L).add (hWk1_int.const_mul (Nat.factorial r : ℝ))).mono' ?_ ?_
    · exact (((continuous_abs.pow r).mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).max continuous_const))).mul (hW_cont n)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) r) (Real.exp_pos _).le) (hW_pos n t).le)]
      rcases le_or_gt t 0 with ht | ht
      · exact (hdom_left t ht).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (hW_pos n t).le)))
      · exact (hdom_right t ht.le).trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (pow_nonneg (abs_nonneg t) r) (Real.exp_pos _).le)))
  let a : ℕ → ℕ → ℝ := fun n r => (∫ t : ℝ, t ^ r * W n t) / ((Nat.factorial r : ℝ) * Z n)
  let rem : ℕ → ℕ → ℝ := fun n k =>
    (∫ t : ℝ, (Real.exp ((k : ℝ) * t) -
      ∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t) / Z n
  have hexp : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ d →
      M (n + k) / (M n * B n ^ k) = 1 + (∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r) + rem n k := by
    intro n hn k _
    have htr_int : ∀ r : ℕ, Integrable (fun t : ℝ => t ^ r * W n t) := fun r =>
      (hpow_int n hn r 0).mono' (((continuous_pow r).mul (hW_cont n)).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (hW_pos n t)]; simp)
    have hratio : M (n + k) / (M n * B n ^ k) = (∫ t : ℝ, Real.exp ((k : ℝ) * t) * W n t) / Z n := by
      have hM0 := (hMk_eq n 0).2
      simp only [Nat.add_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] at hM0
      rw [(hMk_eq n k).2, hM0]
      have hc_ne : (1 / 2 : ℝ) * Real.exp (-V n (ySeq n)) ≠ 0 := (mul_pos (by norm_num) (Real.exp_pos _)).ne'
      have hBk_ne : B n ^ k ≠ 0 := (pow_pos (hB_pos n) k).ne'
      have hZ_ne : Z n ≠ 0 := (hZ_pos n).ne'
      dsimp only [Z]; field_simp [hc_ne, hBk_ne, hZ_ne]
    rw [hratio]
    have hpoly_int : Integrable (fun t : ℝ =>
        (∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t) := by
      have hrew : (fun t : ℝ => (∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t) =
          fun t : ℝ => ∑ r ∈ Finset.range (d + 1), (((k : ℝ) ^ r / (Nat.factorial r : ℝ)) * (t ^ r * W n t)) := by
        ext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by rw [mul_pow]; ring
      rw [hrew]; exact integrable_finset_sum' _ _ fun r _ => (htr_int r).const_mul _
    have hsub_eq : (∫ t : ℝ, (Real.exp ((k : ℝ) * t) -
        ∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t) =
        (∫ t : ℝ, Real.exp ((k : ℝ) * t) * W n t) -
        (∫ t : ℝ, (∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t) := by
      have h1 : (fun t : ℝ => (Real.exp ((k : ℝ) * t) -
          ∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t) =
          fun t : ℝ => Real.exp ((k : ℝ) * t) * W n t -
            (∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t := by ext t; ring
      rw [h1, integral_sub (hMk_eq n k).1 hpoly_int]
    have hpoly_val : (∫ t : ℝ, (∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t) / Z n =
        1 + ∑ r ∈ Finset.Icc 1 d, a n r * (k : ℝ) ^ r := by
      have hrew : (fun t : ℝ => (∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t) =
          fun t : ℝ => ∑ r ∈ Finset.range (d + 1), (((k : ℝ) ^ r / (Nat.factorial r : ℝ)) * (t ^ r * W n t)) := by
        ext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by rw [mul_pow]; ring
      rw [hrew, integral_finset_sum' _ _ fun r _ => (htr_int r).const_mul _, Finset.sum_div, Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, integral_const_mul]
      rw [div_self (hZ_pos n).ne', add_comm]; congr 1
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; exact Finset.mem_Icc.mpr ⟨by lia, by have := Finset.mem_range.mp hm; lia⟩
      · intro m1 _ m2 _ h; lia
      · intro r hr; exact ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; lia), by have := Finset.mem_Icc.mp hr; lia⟩
      · intro m _; dsimp only [a]; ring
    dsimp only [rem]; rw [hsub_eq, sub_div, hpoly_val]; ring
  -- Master concentration limit using `logConcave_single_n_moment_bound`!
  have hmoment_concentrate : ∀ (r k : ℕ), 1 ≤ r →
      Tendsto (fun n : ℕ => (n : ℝ) ^ ((r : ℝ) / 2) *
        ((∫ t : ℝ, |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W n t) / Z n)) atTop (𝓝 0) := by
    intro r k hr1
    set c_K := c_lo * Real.exp (-1) / (8 * C_1)
    set C_M := 12 * (C_1 + C_hi) * Real.exp 1 / c_lo
    set C_u := Real.sqrt (6 / c_lo)
    set C_in := (Real.exp ((k : ℝ) / 2 + 1 / 2) * (2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) * Real.sqrt C_M) /
      (2 * Real.exp (-1 / 2) * (Real.sqrt c_K) ^ (r + 1))
    set C_out := ((2 : ℝ) ^ (r + 2) * (Nat.factorial r : ℝ) * Real.sqrt (C_M * C_u)) / (2 * Real.exp (-1 / 2))
    set c_tail := c_K / (16 * C_u)
    have hcK_pos : 0 < c_K := by positivity
    have hCM_pos : 0 < C_M := by positivity
    have hCu_pos : 0 < C_u := Real.sqrt_pos.mpr (by positivity)
    have hct_pos : 0 < c_tail := by positivity
    have hev_clean : ∀ᶠ n : ℕ in atTop,
        1 ≤ n ∧ 1 ≤ uSeq n ∧ (4 : ℝ) * ((k : ℝ) + 1) ≤ (c_K / 2) * (n : ℝ) ∧
        1 / Real.sqrt (C_M * (n : ℝ) * uSeq n) ≤ 1 / (2 * uSeq n) := by
      have hu1 := huSeq_tendsto.eventually (eventually_ge_atTop (1 : ℝ))
      have hn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
      have hn_k : ∀ᶠ n : ℕ in atTop, (4 : ℝ) * ((k : ℝ) + 1) ≤ (c_K / 2) * (n : ℝ) := by
        obtain ⟨N, hN⟩ := exists_nat_gt ((4 * ((k : ℝ) + 1)) / (c_K / 2))
        filter_upwards [eventually_ge_atTop N] with n hn
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hlt := (div_lt_iff₀ (by positivity : 0 < c_K / 2)).mp hN
        nlinarith
      have hn_win : ∀ᶠ n : ℕ in atTop, (4 * C_u / C_M) ^ 2 ≤ (n : ℝ) := by
        obtain ⟨N, hN⟩ := exists_nat_gt ((4 * C_u / C_M) ^ 2)
        filter_upwards [eventually_ge_atTop N] with n hn
        exact hN.le.trans (Nat.cast_le.mpr hn)
      filter_upwards [hn1, hu1, hn_k, hn_win] with n hn hu hnk hnw
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hu_ub := mode_le_sqrt_n hc_lo hn hu hL1_lo (huSeq n).2
      have hsq : 4 * C_u / C_M ≤ Real.sqrt (n : ℝ) := by
        have := Real.sqrt_le_sqrt hnw; rwa [Real.sqrt_sq (by positivity)] at this
      have h4u : 4 * uSeq n ≤ C_M * (n : ℝ) := by
        have h1 : 4 * C_u ≤ C_M * Real.sqrt (n : ℝ) := by have := (div_le_iff₀ hCM_pos).mp hsq; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_pos.mpr hn_pos).le
        rw [mul_assoc C_M, Real.mul_self_sqrt hn_pos.le] at h2
        linarith
      refine ⟨hn, hu, hnk, div_le_div_of_nonneg_left zero_le_one (by positivity) ?_⟩
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * uSeq n)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hbd_ev : ∀ᶠ n : ℕ in atTop,
        ‖(n : ℝ) ^ ((r : ℝ) / 2) * ((∫ t : ℝ, |t| ^ r * Real.exp (max ((k : ℝ) * t) 0) * W n t) / Z n)‖ ≤
          C_in / (Real.sqrt (uSeq n)) ^ r +
          C_out * (n : ℝ) ^ (((r : ℝ) + 3 / 2) / 2) * Real.exp (-c_tail * Real.sqrt (n : ℝ)) := by
      filter_upwards [hev_clean] with n ⟨hn, hu, hnk, hwin⟩
      have hW0 : Integrable (W n) := by
        simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using (hMk_eq n 0).1
      exact logConcave_single_n_moment_bound hc_lo hC1 hChi hn hu hd1 hd2 hL1_np hL1_lo hL1_hi
        hL2_lo hL2_hi (huSeq n).2 hnk hwin hW0 (hpow_int n hn r k)
    have hlim_in : Tendsto (fun n : ℕ => C_in / (Real.sqrt (uSeq n)) ^ r) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (uSeq n)) atTop atTop :=
        (tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun x hx => by
          have := Real.sqrt_le_sqrt hx; rw [Real.sqrt_sq (le_max_right b 0)] at this; exact (le_max_left b 0).trans this⟩).comp huSeq_tendsto
      have hpow : Tendsto (fun n : ℕ => (Real.sqrt (uSeq n)) ^ r) atTop atTop :=
        (tendsto_pow_atTop (by lia : r ≠ 0)).comp hsq
      simpa using tendsto_const_nhds.div_atTop hpow
    have hlim_out : Tendsto (fun n : ℕ => C_out * (n : ℝ) ^ (((r : ℝ) + 3 / 2) / 2) * Real.exp (-c_tail * Real.sqrt (n : ℝ)))
        atTop (𝓝 0) := by
      set m := r + 3
      refine squeeze_zero_norm' (a := fun n : ℕ =>
        C_out * ((Nat.factorial m : ℝ) / c_tail ^ m) * (n : ℝ) ^ (-(3 / 4 : ℝ))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hexp_bd := pow_mul_exp_neg_le_fact m hct_pos (Real.sqrt_nonneg (n : ℝ))
        have hsqrt_m : (Real.sqrt (n : ℝ)) ^ m = (n : ℝ) ^ ((m : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        have hdiv : Real.exp (-c_tail * Real.sqrt (n : ℝ)) ≤
            ((Nat.factorial m : ℝ) / c_tail ^ m) * (n : ℝ) ^ (-((m : ℝ) / 2)) := by
          rw [Real.rpow_neg hn_pos.le, ← hsqrt_m, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr hn_pos) m), mul_comm]
          exact hexp_bd
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ C_out * (n : ℝ) ^ (((r : ℝ) + 3 / 2) / 2))
        refine hmul.trans_eq ?_
        have hpow : (n : ℝ) ^ (((r : ℝ) + 3 / 2) / 2) * (n : ℝ) ^ (-((m : ℝ) / 2)) = (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [m]; push_cast; ring
        calc C_out * (n : ℝ) ^ (((r : ℝ) + 3 / 2) / 2) * (((Nat.factorial m : ℝ) / c_tail ^ m) * (n : ℝ) ^ (-((m : ℝ) / 2)))
            = C_out * ((Nat.factorial m : ℝ) / c_tail ^ m) * ((n : ℝ) ^ (((r : ℝ) + 3 / 2) / 2) * (n : ℝ) ^ (-((m : ℝ) / 2))) := by ring
          _ = _ := by rw [hpow]
      · simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop).const_mul _
    exact squeeze_zero_norm' hbd_ev (by simpa using hlim_in.add hlim_out)
  have ha_lim : ∀ r ∈ Finset.Icc 1 d, Tendsto (fun n : ℕ => (n : ℝ) ^ ((r : ℝ) / 2) * a n r) atTop (𝓝 0) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    refine squeeze_zero_norm' (a := fun n : ℕ => (1 / (Nat.factorial r : ℝ)) * ((n : ℝ) ^ ((r : ℝ) / 2) *
        ((∫ t : ℝ, |t| ^ r * Real.exp (max ((0 : ℕ) * t) 0) * W n t) / Z n))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
      dsimp only [a]; rw [abs_div, abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (hZ_pos n))]
      have hint_abs : |∫ t : ℝ, t ^ r * W n t| ≤ ∫ t : ℝ, |t| ^ r * Real.exp (max ((0 : ℕ) * t) 0) * W n t := by
        rw [← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (hW_pos n t)]; simp
      calc (n : ℝ) ^ ((r : ℝ) / 2) * (|∫ t : ℝ, t ^ r * W n t| / ((Nat.factorial r : ℝ) * Z n))
          ≤ (n : ℝ) ^ ((r : ℝ) / 2) * ((∫ t : ℝ, |t| ^ r * Real.exp (max ((0 : ℕ) * t) 0) * W n t) / ((Nat.factorial r : ℝ) * Z n)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hint_abs (by positivity)) (Real.rpow_nonneg hn_pos.le _)
        _ = (1 / (Nat.factorial r : ℝ)) * ((n : ℝ) ^ ((r : ℝ) / 2) * ((∫ t : ℝ, |t| ^ r * Real.exp (max ((0 : ℕ) * t) 0) * W n t) / Z n)) := by ring
    · simpa using (hmoment_concentrate r 0 hr1).const_mul (1 / (Nat.factorial r : ℝ))
  have hrem_lim : ∀ k : ℕ, k ≤ d → Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / 2) * rem n k) atTop (𝓝 0) := by
    intro k _
    set Ck : ℝ := (k : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)
    refine squeeze_zero_norm' (a := fun n : ℕ => Ck * ((n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) *
        ((∫ t : ℝ, |t| ^ (d + 1) * Real.exp (max ((k : ℝ) * t) 0) * W n t) / Z n))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
      dsimp only [rem]; rw [abs_div, abs_of_pos (hZ_pos n)]
      have hpt_tb : ∀ t : ℝ, ‖(Real.exp ((k : ℝ) * t) -
          ∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t‖ ≤
          Ck * (|t| ^ (d + 1) * Real.exp (max ((k : ℝ) * t) 0) * W n t) := fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hW_pos n t)]
        have htb := exp_taylor_rem_abs_le d ((k : ℝ) * t)
        have habsk : |(k : ℝ) * t| = (k : ℝ) * |t| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        rw [habsk, mul_pow] at htb
        calc |Real.exp ((k : ℝ) * t) - ∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)| * W n t
            ≤ ((k : ℝ) ^ (d + 1) * |t| ^ (d + 1) * Real.exp (max ((k : ℝ) * t) 0) / (Nat.factorial (d + 1) : ℝ)) * W n t :=
              mul_le_mul_of_nonneg_right htb (hW_pos n t).le
          _ = Ck * (|t| ^ (d + 1) * Real.exp (max ((k : ℝ) * t) 0) * W n t) := by dsimp only [Ck]; ring
      have hint_rem : |∫ t : ℝ, (Real.exp ((k : ℝ) * t) -
          ∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t| ≤
          Ck * ∫ t : ℝ, |t| ^ (d + 1) * Real.exp (max ((k : ℝ) * t) 0) * W n t := by
        rw [← Real.norm_eq_abs, ← integral_const_mul]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        have hdom_i := (hpow_int n hn (d + 1) k).const_mul Ck
        have hfn_i : Integrable (fun t : ℝ => ‖(Real.exp ((k : ℝ) * t) -
            ∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t‖) :=
          hdom_i.mono' (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
            (continuous_finset_sum' _ _ fun r _ => (((continuous_const.mul continuous_id).pow r).div_const _))).mul
              (hW_cont n)).norm.aestronglyMeasurable (Eventually.of_forall fun t => by rw [norm_norm]; exact hpt_tb t)
        exact integral_mono hfn_i hdom_i hpt_tb
      have hpow_le : (n : ℝ) ^ ((d : ℝ) / 2) ≤ (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
      calc (n : ℝ) ^ ((d : ℝ) / 2) * (|∫ t : ℝ, (Real.exp ((k : ℝ) * t) -
              ∑ r ∈ Finset.range (d + 1), ((k : ℝ) * t) ^ r / (Nat.factorial r : ℝ)) * W n t| / Z n)
          ≤ (n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * ((Ck * ∫ t : ℝ, |t| ^ (d + 1) * Real.exp (max ((k : ℝ) * t) 0) * W n t) / Z n) :=
            mul_le_mul hpow_le (div_le_div_of_nonneg_right hint_rem (hZ_pos n).le)
              (div_nonneg (abs_nonneg _) (hZ_pos n).le) (Real.rpow_nonneg hn_pos.le _)
        _ = Ck * ((n : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * ((∫ t : ℝ, |t| ^ (d + 1) * Real.exp (max ((k : ℝ) * t) 0) * W n t) / Z n)) := by ring
    · simpa using (hmoment_concentrate (d + 1) k (by lia)).const_mul Ck
  exact ⟨B, a, rem, fun n => (hcov_int n).2.2, hB_pos, hexp, ha_lim, hrem_lim⟩

/-- **`GRH19b.2` (Universal Log-Concave Exponential-Curvature Kernel All-Degree GORZ Theorem):**
    For ANY strictly positive `C²` kernel `Φ : ℝ → ℝ` on `[0, ∞)` satisfying the two-sided
    exponential curvature bounds `c_lo e^{2u} ≤ -L''(u) ≤ C_hi e^{2u}`, `-L'(u) ≤ C_1 e^{2u}`,
    `L'(0) = 0`, `L'(u) ≤ 0` (`L = log ∘ Φ`), the associated Pólya–Jensen sequence
    `γ n = (n! / (2n)!) * ∫_{u > 0} u^{2n} Φ(u) du` satisfies the Griffin–Ono–Rolen–Zagier
    all-degree asymptotic hyperbolicity theorem:
    `∀ d ≥ 1, ∃ N₀ : ℕ, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly γ d n)`! -/
theorem logConcave_expCurvature_kernel_gorz {Φ : ℝ → ℝ} {c_lo C_1 C_hi : ℝ}
    (hc_lo : 0 < c_lo) (hC1 : 0 < C_1) (hChi : 0 < C_hi)
    (hpos : ∀ u : ℝ, 0 ≤ u → 0 < Φ u)
    (hd1 : ∀ u : ℝ, 0 ≤ u → HasDerivAt (fun t => Real.log (Φ t)) (deriv (fun t => Real.log (Φ t)) u) u)
    (hd2 : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) u) u)
    (hL1_0 : deriv (fun t => Real.log (Φ t)) 0 = 0)
    (hL1_np : ∀ u : ℝ, 0 ≤ u → deriv (fun t => Real.log (Φ t)) u ≤ 0)
    (hL2_lo : ∀ u : ℝ, 0 ≤ u → c_lo * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) u)
    (hL1_hi : ∀ u : ℝ, 0 ≤ u → -deriv (fun t => Real.log (Φ t)) u ≤ C_1 * Real.exp (2 * u))
    (hL2_hi : ∀ u : ℝ, 0 ≤ u → -iteratedDeriv 2 (fun t => Real.log (Φ t)) u ≤ C_hi * Real.exp (2 * u)) :
    let γ : ℕ → ℝ := fun n =>
      ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u
    ∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly γ d n) := by
  dsimp only
  intro d hd
  obtain ⟨B, a, rem, hM_pos, hB_pos, hexp, ha_lim, hrem_lim⟩ :=
    logConcave_expCurvature_kernel_gorz_data hc_lo hC1 hChi hpos hd1 hd2 hL1_0 hL1_np hL2_lo hL1_hi hL2_hi d hd
  exact (gorz_all_deg_eventually_hyperbolic hM_pos hd hB_pos hexp ha_lim hrem_lim).2

end

#print axioms logConcave_expCurvature_kernel_gorz_data
#print axioms logConcave_expCurvature_kernel_gorz

end ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelConcentrationEngine
