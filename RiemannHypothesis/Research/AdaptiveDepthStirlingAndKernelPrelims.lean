module

public import RiemannHypothesis.Research.ScalarKernelEulerGammaAsymptoticAndCertIngestion
public import RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveDepthStirlingAndKernelPrelims

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelPointToRayPropagationAndJKRecurrence
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaLogMomentAsymptoticEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelEulerGammaAsymptoticAndCertIngestion

@[expose] public section

/-!
# `GRH52a` Part 1 — Universal Adaptive-Depth Debit Boundary `D^{ψ(c)} / √(log D)` & Cross-Pven Comparison

Formalizes Tier B (Batch 20 `ARITHMETIC_IDENTITIES_Batch20.md` + `REPORT_Codex_GapPlacement_Batch20.md`) as a
universal all-scale, all-media theorem BEFORE any single-point guardrail:
1. **`psiAdaptive c = -1/4 + c * (1 - log(4c))`:** strictly decreasing on `[1/4, ∞)` with `psiAdaptive (1/4) = 0`,
   strictly negative for all `c > 1/4`, and unique high-depth threshold `c_*(ε) > 1/4` for every `ε > 0`;
2. **Self-contained two-sided Stirling envelope (`exp(3/4) * √k * (k/e)^k ≤ k! ≤ exp(1) * √k * (k/e)^k`)**
   for every `k ≥ 1`, plus elementary log-moment upper/lower bounds on `L*_{a,k}` for ANY arithmetic medium
   `0 ≤ a n ≤ τ(n)`, `a 1 = 1` (ordinary `1`, `τ`, finite Pven wheels `W`, and PrimeEX);
3. **High-depth universal scaling (`c > 1/4`):** `L*_{a,k(D)}` with `k(D) = ⌈c * log D⌉` lies in
   `[c_lo * D^{psiAdaptive c} / √(log D), c_hi * D^{psiAdaptive c} / √(log D)]` for all large `D`;
4. **Low-side sharpness (`0 < c < 1/4`) on `a = τ`:** summing divisor multiples on `[Y, 2Y]`,
   `Y = ⌊D^{1/2 - 2c}⌋`, proves `c_tau * √(log D) ≤ L*_{τ,k(D)}` (diverging faster than `1 / log D`),
   pinning `c = 1/4` as the exact global bisection across ALL media;
5. **Cross-Pven wheel hierarchy:** `C_o < C_{W_2} < C_{W_3} < C_{W_5} < C_{W_7} < C_PX` retaining each
   Pven's Euler multiplier and `RH-GUARD-28` one-sided Mellin collar.
-/

-- ============================================================================
-- SECTION 1: ADAPTIVE EXPONENT `psiAdaptive`, PVEN WHEEL FACTORS & STIRLING
-- ============================================================================

noncomputable section

/-- Adaptive-depth asymptotic exponent `ψ(c) = -1/4 + c * (1 - log(4c))`. -/
noncomputable def psiAdaptive (c : ℝ) : ℝ :=
  -(1 / 4 : ℝ) + c * (1 - Real.log (4 * c))

/-- Exact normalized debit constant for a finite Pven wheel `W`: `C_o / ∏_{p ∈ W} (1 - p^{-2})`. -/
noncomputable def pvenWheelDebitFactor (W : Finset ℕ) : ℝ :=
  (Real.sqrt Real.pi / 2) / ∏ p ∈ W, (1 - ((p : ℝ) ^ (2 : ℕ))⁻¹)

/-- Normalized adaptive-depth debit sum `L*_{a,k} = C_a √x ∑_{n ≥ 1} (a n / √n) f_k(n x)`. -/
noncomputable def normalizedAdaptiveDebit (C_a x : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  C_a * Real.sqrt x * ∑' n : ℕ, (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
    (scalarKernelF k (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k)

lemma psiAdaptive_properties :
    psiAdaptive (1 / 4 : ℝ) = 0 ∧
    (∀ c : ℝ, 1 / 4 < c → psiAdaptive c < 0) ∧
    StrictAntiOn psiAdaptive (Set.Ici (1 / 4 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃! c : ℝ, 1 / 4 < c ∧ psiAdaptive c = -ε) := by
  have h14 : psiAdaptive (1 / 4 : ℝ) = 0 := by
    unfold psiAdaptive
    have h4 : (4 : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
    rw [h4, Real.log_one]; norm_num
  have hanti : StrictAntiOn psiAdaptive (Set.Ici (1 / 4 : ℝ)) := by
    intro c₁ hc₁ c₂ hc₂ hlt
    have hc1_pos : (0 : ℝ) < c₁ := lt_of_lt_of_le (by norm_num) hc₁
    have hc2_pos : (0 : ℝ) < c₂ := lt_trans hc1_pos hlt
    have h4c1 : 1 ≤ 4 * c₁ := by linarith [show (1 / 4 : ℝ) ≤ c₁ from hc₁]
    have hlog4c1 : 0 ≤ Real.log (4 * c₁) := Real.log_nonneg h4c1
    have hdiv_pos : 0 < c₁ / c₂ := div_pos hc1_pos hc2_pos
    have hdiv_lt : c₁ / c₂ < 1 := (div_lt_one hc2_pos).mpr hlt
    have hlog_ineq : Real.log (c₁ / c₂) < c₁ / c₂ - 1 :=
      Real.log_lt_sub_one_of_pos hdiv_pos hdiv_lt.ne
    have hlog_diff : Real.log (4 * c₂) - Real.log (4 * c₁) = -Real.log (c₁ / c₂) := by
      rw [Real.log_div hc1_pos.ne' hc2_pos.ne', Real.log_mul (by norm_num) hc2_pos.ne',
        Real.log_mul (by norm_num) hc1_pos.ne']
      ring
    have hc2_mul : c₂ - c₁ < c₂ * (Real.log (4 * c₂) - Real.log (4 * c₁)) := by
      rw [hlog_diff]
      have h1 : 1 - c₁ / c₂ < -Real.log (c₁ / c₂) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hc2_pos
      have h3 : c₂ * (1 - c₁ / c₂) = c₂ - c₁ := by field_simp [hc2_pos.ne']
      linarith
    have hlin : (c₂ - c₁) * (1 - Real.log (4 * c₁)) ≤ c₂ - c₁ := by nlinarith
    unfold psiAdaptive
    have halg : -(1 / 4 : ℝ) + c₂ * (1 - Real.log (4 * c₂)) - (-(1 / 4 : ℝ) + c₁ * (1 - Real.log (4 * c₁))) =
        (c₂ - c₁) * (1 - Real.log (4 * c₁)) - c₂ * (Real.log (4 * c₂) - Real.log (4 * c₁)) := by ring
    linarith
  have hneg : ∀ c : ℝ, 1 / 4 < c → psiAdaptive c < 0 := fun c hc => by
    have := hanti (by norm_num : (1 / 4 : ℝ) ∈ Set.Ici (1 / 4 : ℝ)) hc.le hc
    linarith [h14]
  refine ⟨h14, hneg, hanti, fun ε hε => ?_⟩
  -- For c ≥ 1, 1 - log(4c) ≤ 1 - log 4 < 0; in fact since 4 > e (exp 1 < 3 < 4), 1 < log 4!
  have hlog4 : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  set d : ℝ := Real.log 4 - 1
  have hd_pos : 0 < d := by linarith
  set B : ℝ := max 1 (ε / d + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_quarter : (1 / 4 : ℝ) ≤ B := by linarith
  have hlogB : Real.log 4 ≤ Real.log (4 * B) := Real.log_le_log (by norm_num) (by linarith)
  have hpsiB : psiAdaptive B ≤ -ε := by
    unfold psiAdaptive
    have h1 : 1 - Real.log (4 * B) ≤ -d := by linarith
    have h2 : B * (1 - Real.log (4 * B)) ≤ B * (-d) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : ε / d ≤ B := by linarith [le_max_right 1 (ε / d + 1)]
    have h4 : ε ≤ B * d := (div_le_iff₀ hd_pos).mp h3
    linarith
  have hcont : ContinuousOn psiAdaptive (Set.Icc (1 / 4 : ℝ) B) := by
    refine continuousOn_const.add (continuousOn_id.mul (continuousOn_const.sub ?_))
    exact ContinuousOn.comp Real.continuousOn_log (continuousOn_const.mul continuousOn_id)
      (fun x hx => by
        have hxpos : 0 < x := by linarith [(Set.mem_Icc.mp hx).1]
        exact mul_ne_zero (by norm_num) hxpos.ne')
  have hivt := intermediate_value_Icc' hB_quarter hcont ⟨hpsiB, by linarith [h14]⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := hivt
  have hc_gt : 1 / 4 < c := by
    rcases eq_or_lt_of_le hc_mem.1 with h1 | hlt
    · rw [← h1, h14] at hc_eq; linarith
    · exact hlt
  refine ⟨c, ⟨hc_gt, hc_eq⟩, fun c' ⟨hc'1, hc'eq⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti hc'1.le hc_gt.le hlt; linarith
  · have := hanti hc_gt.le hc'1.le hgt; linarith

-- ============================================================================
-- SECTION 2: SELF-CONTAINED TWO-SIDED STIRLING ENVELOPE FOR `k!`
-- ============================================================================

private lemma log_div_step_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 / ((2 * n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      2 / ((2 * n + 1 : ℕ) : ℝ) + 2 / ((2 * n + 1 : ℕ) : ℝ) ^ 3 := by
  set t : ℝ := 1 / ((2 * n + 1 : ℕ) : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 3 := by
    have h3 : (3 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 3 ≤ 2 * n + 1)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
  have ht_lt1 : t < 1 := by linarith
  have hratio : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = (1 + t) / (1 - t) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hden : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [t]
    field_simp [hn_pos.ne', hden]
    push_cast; ring
  have hlog_eq : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  -- Lower bound: f(u) = log(1+u) - log(1-u) - 2u is strictly increasing on [0, t]
  have hlo : 2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
    rw [hlog_eq]
    let f : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
    have hmono : MonotoneOn f (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · refine ContinuousOn.fun_sub (ContinuousOn.fun_sub ?_ ?_) (continuousOn_const.mul continuousOn_id)
        · exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            fun u hu => ne_of_gt (by
              have h0 : 0 ≤ u := (Set.mem_Icc.mp hu).1
              linarith [ht_lt1])
        · exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
            fun u hu => ne_of_gt (by
              have hut : u ≤ t := (Set.mem_Icc.mp hu).2
              linarith [ht_lt1])
      · intro u hu
        rw [interior_Icc] at hu
        have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
        have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
        have d1 := ((hasDerivAt_id' u).const_add 1).log hu1
        have d2 := ((hasDerivAt_id' u).const_sub 1).log hu2
        have d3 := (hasDerivAt_id' u).const_mul 2
        exact ((d1.fun_sub d2).fun_sub d3).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := hu.1
        have hut : u < t := hu.2
        have hu1 : 1 + u ≠ 0 := by linarith
        have hu2 : 1 - u ≠ 0 := by linarith
        have hderiv : HasDerivAt f (1 / (1 + u) - (-1) / (1 - u) - 2 * 1) u := by
          have d1 := ((hasDerivAt_id' u).const_add 1).log hu1
          have d2 := ((hasDerivAt_id' u).const_sub 1).log hu2
          have d3 := (hasDerivAt_id' u).const_mul 2
          exact (d1.fun_sub d2).fun_sub d3
        rw [hderiv.deriv]
        have hval : 1 / (1 + u) - (-1) / (1 - u) - 2 * 1 = 2 * u ^ 2 / ((1 + u) * (1 - u)) := by
          field_simp [hu1, hu2]; ring
        rw [hval]
        have h1u : 0 < 1 + u := by linarith
        have h2u : 0 < 1 - u := by linarith
        positivity
    have hf0 := hmono (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le) ht_pos.le
    simp only [f, add_zero, sub_zero, Real.log_one, mul_zero] at hf0
    linarith
  -- Upper bound: g(u) = 2u + 2u^3 - (log(1+u) - log(1-u)) is increasing on [0, t]
  have hhi : Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 2 * t ^ 3 := by
    rw [hlog_eq]
    let g : ℝ → ℝ := fun u => 2 * u + 2 * u ^ 3 - (Real.log (1 + u) - Real.log (1 - u))
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · refine ContinuousOn.fun_sub ((continuousOn_const.mul continuousOn_id).fun_add
          (continuousOn_const.mul (continuousOn_id.pow 3))) (ContinuousOn.fun_sub ?_ ?_)
        · exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            fun u hu => ne_of_gt (by
              have h0 : 0 ≤ u := (Set.mem_Icc.mp hu).1
              linarith [ht_lt1])
        · exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
            fun u hu => ne_of_gt (by
              have hut : u ≤ t := (Set.mem_Icc.mp hu).2
              linarith [ht_lt1])
      · intro u hu
        rw [interior_Icc] at hu
        have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
        have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
        have d1 := (hasDerivAt_id' u).const_mul 2
        have d2 := (hasDerivAt_pow 3 u).const_mul 2
        have d3 := ((hasDerivAt_id' u).const_add 1).log hu1
        have d4 := ((hasDerivAt_id' u).const_sub 1).log hu2
        exact ((d1.fun_add d2).fun_sub (d3.fun_sub d4)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := hu.1
        have hut : u < t := hu.2
        have hu1 : 1 + u ≠ 0 := by linarith
        have hu2 : 1 - u ≠ 0 := by linarith
        have hderiv : HasDerivAt g (2 * 1 + 2 * ((3 : ℕ) * u ^ 2) - (1 / (1 + u) - (-1) / (1 - u))) u := by
          have d1 := (hasDerivAt_id' u).const_mul 2
          have d2 := (hasDerivAt_pow 3 u).const_mul 2
          have d3 := ((hasDerivAt_id' u).const_add 1).log hu1
          have d4 := ((hasDerivAt_id' u).const_sub 1).log hu2
          exact (d1.fun_add d2).fun_sub (d3.fun_sub d4)
        rw [hderiv.deriv]
        have hval : 2 * 1 + 2 * ((3 : ℕ) * u ^ 2) - (1 / (1 + u) - (-1) / (1 - u)) =
            2 * u ^ 2 * (2 - 3 * u ^ 2) / ((1 + u) * (1 - u)) := by
          push_cast; field_simp [hu1, hu2]; ring
        rw [hval]
        have hu_le : u ≤ 1 / 3 := by linarith
        have hu_sq : u ^ 2 ≤ 1 / 9 := by nlinarith
        have hpos1 : 0 < 1 + u := by linarith
        have hpos2 : 0 < 1 - u := by linarith
        have hfac : 0 ≤ 2 - 3 * u ^ 2 := by linarith
        positivity
    have hg0 := hmono (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le) ht_pos.le
    simp only [g, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      sub_zero, Real.log_one] at hg0
    linarith
  rw [hratio]
  refine ⟨?_, ?_⟩
  · convert hlo using 1; dsimp only [t]; ring
  · convert hhi using 1; dsimp only [t]; ring

lemma factorial_stirling_twoSided (k : ℕ) (hk : 1 ≤ k) :
    Real.exp (3 / 4 : ℝ) * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤ (Nat.factorial k : ℝ) ∧
    (Nat.factorial k : ℝ) ≤ Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  let s : ℕ → ℝ := fun n => Real.log (Nat.factorial n : ℝ) -
    (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ))
  have hs1 : s 1 = 1 := by simp [s]
  have hstep : ∀ n : ℕ, 1 ≤ n → s n - 1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ s (n + 1) ∧ s (n + 1) ≤ s n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hdiff : s (n + 1) - s n = 1 - ((n : ℝ) + 1 / 2) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      dsimp only [s]
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Real.log_div hn1_pos.ne' hn_pos.ne']
      push_cast; ring
    obtain ⟨hlo, hhi⟩ := log_div_step_bounds n hn
    have h2n : ((2 * n + 1 : ℕ) : ℝ) = 2 * ((n : ℝ) + 1 / 2) := by push_cast; ring
    have hprod_lo : 1 ≤ ((n : ℝ) + 1 / 2) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (n : ℝ) + 1 / 2)
      rw [h2n] at h1
      have hid : ((n : ℝ) + 1 / 2) * (2 / (2 * ((n : ℝ) + 1 / 2))) = 1 := by
        have hnz : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
        field_simp [hnz]
      linarith
    have hprod_hi : ((n : ℝ) + 1 / 2) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        1 + 1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ (n : ℝ) + 1 / 2)
      rw [h2n] at h1
      have hnz : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hid : ((n : ℝ) + 1 / 2) * (2 / (2 * ((n : ℝ) + 1 / 2)) + 2 / (2 * ((n : ℝ) + 1 / 2)) ^ 3) =
          1 + 1 / (4 * ((n : ℝ) + 1 / 2) ^ 2) := by field_simp [hnz]; ring
      have hsq_le : 4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n : ℝ) + 1 / 2) ^ 2 := by
        push_cast; nlinarith
      have hdiv_le : 1 / (4 * ((n : ℝ) + 1 / 2) ^ 2) ≤ 1 / (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hsq_le
      linarith
    exact ⟨by linarith, by linarith⟩
  -- Telescoping 3/4 <= s k <= 1 for k >= 1
  have htel : ∀ m : ℕ, (3 / 4 : ℝ) + 1 / (4 * ((m + 1 : ℕ) : ℝ)) ≤ s (m + 1) ∧ s (m + 1) ≤ 1 := by
    intro m; induction m with
    | zero => rw [show (0 + 1 : ℕ) = 1 from rfl, hs1]; norm_num
    | succ m ih =>
      obtain ⟨hlo, hhi⟩ := hstep (m + 1) (by lia)
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hdiff_frac : 1 / (4 * ((m + 1 : ℕ) : ℝ)) - 1 / (4 * ((m + 1 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ)) =
          1 / (4 * ((m + 2 : ℕ) : ℝ)) := by
        have h2eq : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
        have hsub : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [h2eq]; field_simp [hm1.ne', hm2.ne']; linarith
      exact ⟨by rw [show m + 1 + 1 = m + 2 by lia] at *; linarith, by linarith⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hs_lo : (3 / 4 : ℝ) ≤ s (1 + m) := by
    rw [show (1 + m : ℕ) = m + 1 by lia]
    have := (htel m).1
    have hpos : (0 : ℝ) ≤ 1 / (4 * ((m + 1 : ℕ) : ℝ)) := by positivity
    linarith
  have hs_hi : s (1 + m) ≤ 1 := by
    rw [show (1 + m : ℕ) = m + 1 by lia]
    exact (htel m).2
  set N := 1 + m
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 1 ≤ N)
  have hfac_log : Real.log (Nat.factorial N : ℝ) =
      s N + ((N : ℝ) + 1 / 2) * Real.log (N : ℝ) - (N : ℝ) := by dsimp only [s]; ring
  have hpow_log : ∀ C : ℝ, 0 < C →
      Real.log (C * Real.sqrt (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N) =
        Real.log C + ((N : ℝ) + 1 / 2) * Real.log (N : ℝ) - (N : ℝ) := fun C hC => by
    have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (Real.sqrt_pos.mpr hN_pos).ne',
      hsqrt, Real.log_rpow hN_pos, Real.log_pow, Real.log_div hN_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have hC_pos : 0 < Real.exp (3 / 4 : ℝ) := Real.exp_pos _
    rw [← Real.log_le_log_iff (by positivity) hfac_pos, hpow_log _ hC_pos, Real.log_exp, hfac_log]
    linarith
  · have hC_pos : 0 < Real.exp 1 := Real.exp_pos _
    rw [← Real.log_le_log_iff hfac_pos (by positivity), hpow_log _ hC_pos, Real.log_exp, hfac_log]
    linarith

-- ============================================================================
-- SECTION 3: ELEMENTAL LOG-MOMENT UPPER/LOWER BOUNDS & CROSS-PVEN COMPARISON
-- ============================================================================

lemma integrableOn_rpow_sub_half_add_nat_exp (M : ℕ) :
    IntegrableOn (fun u : ℝ => (u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) (Set.Ioi 0) := by
    have hIoc : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) (Set.Ioc 0 1) := by
      have hr : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
      refine hr.mono' (((measurable_id.pow_const (-(1 / 2 : ℝ))).mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_)
      have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) he
    have hIoi : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) (Set.Ioi 1) := by
      have he := (integrableOn_and_integral_exp_neg_Ioi one_pos).1.mono_set (Set.Ioi_subset_Ioi zero_le_one)
      refine he.mono' (((measurable_id.pow_const (-(1 / 2 : ℝ))).mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu1 : (1 : ℝ) ≤ u := (Set.mem_Ioi.mp hu).le
      have hr1 : u ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hu).le _) (Real.exp_pos _).le)]
      simpa using mul_le_mul_of_nonneg_right hr1 (Real.exp_pos (-u)).le
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hIoc.union hIoi
  have h2 : IntegrableOn (fun u : ℝ => u ^ M * Real.exp (-u)) (Set.Ioi 0) := by
    set K : ℝ := (2 * ((max 1 M : ℕ) : ℝ)) ^ M
    have he := ((integrableOn_and_integral_exp_neg_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).1).const_mul K
    refine he.mono' (((measurable_id.pow_const M).mul
      (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hpow_le : u ^ M * Real.exp (-u) ≤ K * Real.exp (-(1 / 2 : ℝ) * u) := by
      by_cases hM0 : M = 0
      · subst hM0
        simp only [pow_zero, one_mul, K]
        exact Real.exp_le_exp.mpr (by linarith)
      · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
        have hlin : u / (2 * (M : ℝ)) ≤ Real.exp (u / (2 * (M : ℝ))) := by
          linarith [Real.add_one_le_exp (u / (2 * (M : ℝ)))]
        have hpow : (u / (2 * (M : ℝ))) ^ M ≤ (Real.exp (u / (2 * (M : ℝ)))) ^ M :=
          pow_le_pow_left₀ (by positivity) hlin M
        have hexpM : (Real.exp (u / (2 * (M : ℝ)))) ^ M = Real.exp ((1 / 2 : ℝ) * u) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          have hM_ne : (M : ℝ) ≠ 0 := by positivity
          field_simp [hM_ne]
        have hMK : (2 * (M : ℝ)) ^ M = K := by
          dsimp only [K]; rw [max_eq_right hM1]
        have huM : u ^ M ≤ K * Real.exp ((1 / 2 : ℝ) * u) := by
          rw [div_pow, hMK] at hpow
          have hden : (0 : ℝ) < K := by dsimp only [K]; positivity
          have h1 := (div_le_iff₀ hden).mp hpow
          rw [hexpM] at h1
          linarith [mul_comm (Real.exp ((1 / 2 : ℝ) * u)) K]
        calc u ^ M * Real.exp (-u) ≤ (K * Real.exp ((1 / 2 : ℝ) * u)) * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right huM (Real.exp_pos _).le
          _ = K * Real.exp (-(1 / 2 : ℝ) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0.le M) (Real.exp_pos _).le)]
    exact hpow_le
  have h12 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) + u ^ M * Real.exp (-u)) (Set.Ioi 0) :=
    Integrable.add h1 h2
  exact h12.congr_fun (fun u _ => (add_mul _ _ _).symm) measurableSet_Ioi

lemma scalarKernelF_unit_lower (k : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ Real.exp (-1)) :
    (1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
        ((Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ)) ≤
      scalarKernelF k x / (2 : ℝ) ^ k := by
  rw [scalarKernelF_eq_gammaLogMoment k hx]
  have hT : 1 ≤ Real.log (1 / x) := by
    rw [Real.le_log_iff_exp_le (one_div_pos.mpr hx)]
    calc Real.exp 1 = (Real.exp (-1))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ x⁻¹ := inv_anti₀ hx hx1
      _ = 1 / x := (one_div x).symm
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi x := fun u hu => by
    have hxlt1 : x < 1 := lt_of_le_of_lt hx1 (Real.exp_lt_one_iff.mpr (by norm_num))
    exact lt_of_lt_of_le hxlt1 hu.1
  have hint_pos : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k)
      (Set.Ioi x) := by
    by_contra bad
    have h0 : (∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k) = 0 :=
      integral_undef bad
    have hF : scalarKernelF k x = 0 := by rw [scalarKernelF_eq_gammaLogMoment k hx, h0, mul_zero]
    exact (scalarKernelF_pos (k := k) hx).ne' hF
  have hmono : (∫ _ in Set.Icc (1 : ℝ) 2, (1 / (Real.sqrt 2 * Real.exp 2)) * (Real.log (1 / x)) ^ k) ≤
      ∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k := by
    have hsub_ae : (Set.Icc (1 : ℝ) 2 : Set ℝ) ≤ᵐ[volume] Set.Ioi x := Eventually.of_forall fun _ hu => hsub hu
    refine le_trans ?_ (setIntegral_mono_set (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k)
      hint_pos ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (lt_trans hx hu).le _)
          (Real.exp_pos _).le) (pow_nonneg (Real.log_nonneg ((one_le_div hx).mpr (Set.mem_Ioi.mp hu).le)) k))
      hsub_ae)
    · refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint_pos.mono_set hsub) measurableSet_Icc fun u hu => ?_
      have hu1 : 1 ≤ u := hu.1
      have hu2 : u ≤ 2 := hu.2
      have hur : 1 / Real.sqrt 2 ≤ u ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hu2 (by norm_num)
      have hue : 1 / Real.exp 2 ≤ Real.exp (-u) := by
        rw [one_div, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      have hul : Real.log (1 / x) ≤ Real.log (u / x) :=
        Real.log_le_log (one_div_pos.mpr hx) (div_le_div_of_nonneg_right hu1 hx.le)
      have hpowl : (Real.log (1 / x)) ^ k ≤ (Real.log (u / x)) ^ k :=
        pow_le_pow_left₀ (by linarith) hul k
      have hprod1 : (1 / Real.sqrt 2) * (1 / Real.exp 2) ≤ u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_le_mul hur hue (by positivity) (by positivity)
      calc (1 / (Real.sqrt 2 * Real.exp 2)) * (Real.log (1 / x)) ^ k
          = ((1 / Real.sqrt 2) * (1 / Real.exp 2)) * (Real.log (1 / x)) ^ k := by ring
        _ ≤ (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * (Real.log (u / x)) ^ k :=
            mul_le_mul hprod1 hpowl (by positivity) (by positivity)
  have hconst_int : ∫ _ in Set.Icc (1 : ℝ) 2, (1 / (Real.sqrt 2 * Real.exp 2)) * (Real.log (1 / x)) ^ k =
      (1 / (Real.sqrt 2 * Real.exp 2)) * (Real.log (1 / x)) ^ k := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hconst_int] at hmono
  have hden_pos : (0 : ℝ) < (Nat.factorial k : ℝ) * Real.sqrt Real.pi * (2 : ℝ) ^ k := by positivity
  calc (1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) * ((Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ))
      = (1 / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)) *
          ((1 / (Real.sqrt 2 * Real.exp 2)) * (Real.log (1 / x)) ^ k) / (2 : ℝ) ^ k := by
          rw [div_pow]; ring
    _ ≤ (1 / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)) *
          (∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / x)) ^ k) / (2 : ℝ) ^ k := by
          gcongr

lemma scalarKernelF_exp_upper {k M n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (halpha : (k : ℝ) / Real.log (1 / x) ≤ (M : ℝ)) :
    let T := Real.log (1 / x)
    let α := (k : ℝ) / T
    scalarKernelF k ((n : ℝ) * x) / (2 : ℝ) ^ k ≤
      ((T / 2) ^ k / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)) * (n : ℝ) ^ (-α) *
        ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u) := by
  intro T α
  have hT : 0 < T := Real.log_pos ((one_lt_div hx).mpr hx1)
  have hα_pos : 0 < α := by positivity
  have hnx : 0 < (n : ℝ) * x := by positivity
  rw [scalarKernelF_eq_gammaLogMoment k hnx]
  have hint_all := integrableOn_rpow_sub_half_add_nat_exp M
  have hdom : ∀ u ∈ Set.Ioi ((n : ℝ) * x),
      u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / ((n : ℝ) * x))) ^ k ≤
        T ^ k * (n : ℝ) ^ (-α) * ((u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u)) := fun u hu => by
    have hu_gt : (n : ℝ) * x < u := hu
    have hu0 : 0 < u := lt_trans hnx hu_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have harg_gt1 : 1 < u / ((n : ℝ) * x) := (one_lt_div hnx).mpr hu_gt
    have hlog_pos : 0 < Real.log (u / ((n : ℝ) * x)) := Real.log_pos harg_gt1
    have hlog_eq : Real.log (u / ((n : ℝ) * x)) = T * (1 + Real.log (u / (n : ℝ)) / T) := by
      have hsplit : u / ((n : ℝ) * x) = (u / (n : ℝ)) * (1 / x) := by field_simp [hn_pos.ne', hx.ne']
      rw [hsplit, Real.log_mul (div_pos hu0 hn_pos).ne' (one_div_pos.mpr hx).ne']
      change Real.log (u / (n : ℝ)) + T = T * (1 + Real.log (u / (n : ℝ)) / T)
      field_simp [hT.ne']; ring
    have hfac_nonneg : 0 ≤ 1 + Real.log (u / (n : ℝ)) / T := by
      have hmul := hlog_pos.le
      rw [hlog_eq] at hmul
      exact nonneg_of_mul_nonneg_right hmul hT
    have hexp_pow : (1 + Real.log (u / (n : ℝ)) / T) ^ k ≤ (u / (n : ℝ)) ^ α := by
      have h1 : 1 + Real.log (u / (n : ℝ)) / T ≤ Real.exp (Real.log (u / (n : ℝ)) / T) := by
        linarith [Real.add_one_le_exp (Real.log (u / (n : ℝ)) / T)]
      have h2 := pow_le_pow_left₀ hfac_nonneg h1 k
      rw [← Real.exp_natCast_mul] at h2
      have h3 : (k : ℝ) * (Real.log (u / (n : ℝ)) / T) = α * Real.log (u / (n : ℝ)) := by
        dsimp only [α]; ring
      rw [h3, mul_comm α, ← Real.rpow_def_of_pos (div_pos hu0 hn_pos)] at h2
      exact h2
    have hlog_pow : (Real.log (u / ((n : ℝ) * x))) ^ k ≤ T ^ k * (u / (n : ℝ)) ^ α := by
      rw [hlog_eq, mul_pow]
      exact mul_le_mul_of_nonneg_left hexp_pow (pow_nonneg hT.le k)
    have hur : u ^ (α - 1 / 2 : ℝ) ≤ u ^ (-(1 / 2 : ℝ)) + u ^ M := by
      by_cases hu1 : u ≤ 1
      · have h1 : u ^ (α - 1 / 2 : ℝ) ≤ u ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
        have hnn : 0 ≤ u ^ M := pow_nonneg hu0.le M
        linarith
      · have hu_ge1 : 1 ≤ u := (not_le.mp hu1).le
        have h1 : u ^ (α - 1 / 2 : ℝ) ≤ u ^ (M : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith [halpha])
        rw [Real.rpow_natCast] at h1
        have hnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
        linarith
    have hsplit_pow : u ^ (-(1 / 2 : ℝ)) * (u / (n : ℝ)) ^ α = (n : ℝ) ^ (-α) * u ^ (α - 1 / 2 : ℝ) := by
      rw [Real.div_rpow hu0.le hn_pos.le, mul_div_assoc', ← Real.rpow_add hu0, div_eq_inv_mul,
        Real.rpow_neg hn_pos.le]
      congr 2; ring
    calc u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / ((n : ℝ) * x))) ^ k
        ≤ u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (T ^ k * (u / (n : ℝ)) ^ α) :=
            mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
      _ = T ^ k * ((u ^ (-(1 / 2 : ℝ)) * (u / (n : ℝ)) ^ α) * Real.exp (-u)) := by ring
      _ = T ^ k * (n : ℝ) ^ (-α) * (u ^ (α - 1 / 2 : ℝ) * Real.exp (-u)) := by rw [hsplit_pow]; ring
      _ ≤ T ^ k * (n : ℝ) ^ (-α) * ((u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hur (Real.exp_pos _).le)
              (mul_nonneg (pow_nonneg hT.le k) (Real.rpow_nonneg hn_pos.le _))
  have hint_pos : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / ((n : ℝ) * x))) ^ k)
      (Set.Ioi ((n : ℝ) * x)) := by
    by_contra bad
    have h0 : (∫ u in Set.Ioi ((n : ℝ) * x), u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) *
        (Real.log (u / ((n : ℝ) * x))) ^ k) = 0 := integral_undef bad
    have hF : scalarKernelF k ((n : ℝ) * x) = 0 := by rw [scalarKernelF_eq_gammaLogMoment k hnx, h0, mul_zero]
    exact (scalarKernelF_pos (k := k) hnx).ne' hF
  have hint_const : IntegrableOn (fun u : ℝ => T ^ k * (n : ℝ) ^ (-α) * ((u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u)))
      (Set.Ioi 0) := hint_all.const_mul (T ^ k * (n : ℝ) ^ (-α))
  have hint_sub : IntegrableOn (fun u : ℝ => T ^ k * (n : ℝ) ^ (-α) * ((u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u)))
      (Set.Ioi ((n : ℝ) * x)) := hint_const.mono_set (Set.Ioi_subset_Ioi hnx.le)
  have h1 : (∫ u in Set.Ioi ((n : ℝ) * x),
        u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / ((n : ℝ) * x))) ^ k) ≤
      T ^ k * (n : ℝ) ^ (-α) * ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u) := by
    have ha := setIntegral_mono_on hint_pos hint_sub measurableSet_Ioi hdom
    have hsub_ae : (Set.Ioi ((n : ℝ) * x) : Set ℝ) ≤ᵐ[volume] Set.Ioi 0 :=
      Eventually.of_forall fun _ hu => Set.Ioi_subset_Ioi hnx.le hu
    have hb : (∫ u in Set.Ioi ((n : ℝ) * x), T ^ k * (n : ℝ) ^ (-α) * ((u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u))) ≤
        ∫ u in Set.Ioi (0 : ℝ), T ^ k * (n : ℝ) ^ (-α) * ((u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u)) :=
      setIntegral_mono_set hint_const ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
        mul_nonneg (mul_nonneg (pow_nonneg hT.le k) (Real.rpow_nonneg (by positivity) _))
          (mul_nonneg (add_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (pow_nonneg (Set.mem_Ioi.mp hu).le _))
            (Real.exp_pos _).le)) hsub_ae
    conv_rhs at hb => rw [integral_const_mul]
    exact ha.trans hb
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc (1 / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)) *
        (∫ u in Set.Ioi ((n : ℝ) * x), u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) * (Real.log (u / ((n : ℝ) * x))) ^ k) / (2 : ℝ) ^ k
      ≤ (1 / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)) *
          (T ^ k * (n : ℝ) ^ (-α) * ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u)) / (2 : ℝ) ^ k := by
          gcongr
    _ = ((T / 2) ^ k / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)) * (n : ℝ) ^ (-α) *
          ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M) * Real.exp (-u) := by
          rw [div_pow]; ring

private lemma sum_inv_Icc_ge_log (M : ℕ) (hM : 1 ≤ M) :
    Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      Real.log (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ≤ (1 : ℝ) / (d : ℝ) := fun d hd => by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((d + 1 : ℕ) : ℝ) / (d : ℝ) by positivity)
    have hrew : ((d + 1 : ℕ) : ℝ) / (d : ℝ) - 1 = (1 : ℝ) / (d : ℝ) := by
      push_cast; field_simp [hd_pos.ne']; ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  have htel : ∑ d ∈ Finset.Icc 1 M, Real.log (((d + 1 : ℕ) : ℝ) / (d : ℝ)) = Real.log ((M + 1 : ℕ) : ℝ) := by
    clear hsum hterm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    induction k with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
    | succ k ih =>
      have hIcc : Finset.Icc 1 (1 + (k + 1)) = insert (1 + (k + 1)) (Finset.Icc 1 (1 + k)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; lia
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), ih (by lia)]
      have hpos2 : (0 : ℝ) < ((1 + (k + 1) : ℕ) : ℝ) := by positivity
      have hpos3 : (0 : ℝ) < ((1 + (k + 1) + 1 : ℕ) : ℝ) := by positivity
      rw [Real.log_div hpos3.ne' hpos2.ne', show ((1 + k + 1 : ℕ) : ℝ) = ((1 + (k + 1) : ℕ) : ℝ) by push_cast; ring]
      ring
  linarith

lemma sum_tau_Icc_lower (Y : ℕ) (hY : 16 ≤ Y) :
    (1 / 4 : ℝ) * (Y : ℝ) * Real.log (Y : ℝ) ≤
      ∑ n ∈ Finset.Icc Y (2 * Y), (n.divisors.card : ℝ) := by
  have h1 : ∑ n ∈ Finset.Icc Y (2 * Y), ((n.divisors.filter (fun d => d ≤ Nat.sqrt Y)).card : ℝ) ≤
      ∑ n ∈ Finset.Icc Y (2 * Y), (n.divisors.card : ℝ) := by
    exact_mod_cast Finset.sum_le_sum fun n _ => Finset.card_filter_le _ _
  have hswap : ∑ n ∈ Finset.Icc Y (2 * Y), (n.divisors.filter (fun d => d ≤ Nat.sqrt Y)).card =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt Y), ((Finset.Icc Y (2 * Y)).filter (fun n => d ∣ n)).card := by
    simp only [Finset.card_filter]
    have hLHS : ∑ n ∈ Finset.Icc Y (2 * Y), ∑ d ∈ n.divisors, (if d ≤ Nat.sqrt Y then 1 else 0) =
        ∑ n ∈ Finset.Icc Y (2 * Y), ∑ d ∈ Finset.Icc 1 (Nat.sqrt Y), (if d ∣ n then 1 else 0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; lia
      rw [← Finset.sum_filter (p := fun d => d ≤ Nat.sqrt Y), ← Finset.sum_filter (p := fun d => d ∣ n)]
      congr 1; ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hdn, _⟩, hds⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdn (by lia), hds⟩, hdn⟩,
        fun ⟨⟨_, hds⟩, hdn⟩ => ⟨⟨hdn, by lia⟩, hds⟩⟩
    rw [hLHS, Finset.sum_comm]
  have hcard_d : ∀ d ∈ Finset.Icc 1 (Nat.sqrt Y),
      Y / d ≤ ((Finset.Icc Y (2 * Y)).filter (fun n => d ∣ n)).card := fun d hd => by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    set lo := (Y + d - 1) / d
    set hi := (2 * Y) / d
    have hinj : (Finset.Icc lo hi).card ≤ ((Finset.Icc Y (2 * Y)).filter (fun n => d ∣ n)).card := by
      refine Finset.card_le_card_of_injOn (fun k => k * d) ?_ (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hd1 h)
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      have hk1 : Y ≤ k * d := by
        have hdm := Nat.div_add_mod (Y + d - 1) d
        have hml := Nat.mod_lt (Y + d - 1) hd1
        have hlo : Y + d - 1 < lo * d + d := by dsimp only [lo]; nlinarith
        have : lo * d ≤ k * d := Nat.mul_le_mul_right d hk.1
        lia
      have hk2 : k * d ≤ 2 * Y :=
        (Nat.mul_le_mul_right d hk.2).trans (by rw [mul_comm hi d]; exact Nat.mul_div_le (2 * Y) d)
      exact ⟨⟨hk1, hk2⟩, ⟨k, mul_comm k d⟩⟩
    have hlen : Y / d ≤ (Finset.Icc lo hi).card := by
      rw [Nat.card_Icc]
      have hd_le_Y : d ≤ Y := le_trans (Finset.mem_Icc.mp hd).2 (Nat.sqrt_le_self Y)
      have hlo_ub : lo * d ≤ Y + d - 1 := Nat.div_mul_le_self (Y + d - 1) d
      have hhi_lb : 2 * Y < (hi + 1) * d := by
        have hdm := Nat.div_add_mod (2 * Y) d
        have hml := Nat.mod_lt (2 * Y) hd1
        dsimp only [hi]; nlinarith
      have hle : lo ≤ hi + 1 := by
        by_contra hgt
        have : (hi + 1) * d ≤ lo * d := Nat.mul_le_mul_right d (by lia)
        lia
      by_contra hlt
      have hlt' : hi + 1 - lo < Y / d := by lia
      have h1 : (hi + 1 - lo + 1) * d ≤ (Y / d) * d := Nat.mul_le_mul_right d hlt'
      have h2 : (Y / d) * d ≤ Y := Nat.div_mul_le_self Y d
      have h3 : (hi + 1 - lo) * d + d ≤ Y := by linarith [show (hi + 1 - lo + 1) * d = (hi + 1 - lo) * d + d by ring]
      have heq : (hi + 1 - lo) * d + lo * d = (hi + 1) * d := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      lia
    exact hlen.trans hinj
  have hR_sum : (Y : ℝ) * ∑ d ∈ Finset.Icc 1 (Nat.sqrt Y), (1 : ℝ) / (d : ℝ) - (Nat.sqrt Y : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt Y), ((Y / d : ℕ) : ℝ) := by
    have hterm : ∀ d ∈ Finset.Icc 1 (Nat.sqrt Y), (Y : ℝ) / (d : ℝ) - 1 ≤ ((Y / d : ℕ) : ℝ) := fun d hd => by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hm := Nat.div_add_mod Y d
      have hmlt := Nat.mod_lt Y hd1
      have h1 : (Y : ℝ) = (d : ℝ) * ((Y / d : ℕ) : ℝ) + ((Y % d : ℕ) : ℝ) := by exact_mod_cast hm.symm
      have h2 : ((Y % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmlt
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
      nlinarith
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show Nat.sqrt Y + 1 - 1 = Nat.sqrt Y by lia, nsmul_eq_mul, mul_one] at hs
    simpa [Finset.mul_sum, div_eq_mul_inv] using hs
  have hsqrt1 : 1 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by lia)
  have hharm := sum_inv_Icc_ge_log (Nat.sqrt Y) hsqrt1
  have hlog_sq : (1 / 2 : ℝ) * Real.log (Y : ℝ) ≤ Real.log ((Nat.sqrt Y + 1 : ℕ) : ℝ) := by
    have hYlt : Y < (Nat.sqrt Y + 1) ^ 2 := Nat.lt_succ_sqrt' Y
    have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
    have h1 : Real.log (Y : ℝ) ≤ Real.log (((Nat.sqrt Y + 1 : ℕ) : ℝ) ^ 2) :=
      Real.log_le_log hYpos (by exact_mod_cast hYlt.le)
    rw [Real.log_pow] at h1
    push_cast at h1 ⊢
    linarith
  have hsq_le : (Nat.sqrt Y : ℝ) ≤ (1 / 4 : ℝ) * (Y : ℝ) * Real.log (Y : ℝ) := by
    have hY_ge16 : (16 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hsq_r : (Nat.sqrt Y : ℝ) ≤ Real.sqrt (Y : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (by rw [sq]; exact Nat.sqrt_le Y : Nat.sqrt Y ^ 2 ≤ Y)
    have h4sq : 4 * Real.sqrt (Y : ℝ) ≤ (Y : ℝ) := by
      have h1 : (4 * Real.sqrt (Y : ℝ)) ^ 2 = 16 * (Y : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h2 : 16 * (Y : ℝ) ≤ (Y : ℝ) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) (by nlinarith)
    have hlog16 : 1 ≤ Real.log (Y : ℝ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact Real.exp_one_lt_d9.le.trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hlog16 (by linarith : 0 ≤ (Y : ℝ))]
  have hcast : (∑ n ∈ Finset.Icc Y (2 * Y), (n.divisors.filter (fun d => d ≤ Nat.sqrt Y)).card : ℝ) =
      (∑ d ∈ Finset.Icc 1 (Nat.sqrt Y), ((Finset.Icc Y (2 * Y)).filter (fun n => d ∣ n)).card : ℝ) := by
    exact_mod_cast hswap
  have hcast2 : ∑ d ∈ Finset.Icc 1 (Nat.sqrt Y), ((Y / d : ℕ) : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt Y), (((Finset.Icc Y (2 * Y)).filter (fun n => d ∣ n)).card : ℝ) := by
    exact_mod_cast Finset.sum_le_sum hcard_d
  have hYpos : (0 : ℝ) ≤ (Y : ℝ) := by positivity
  have hmul_harm := mul_le_mul_of_nonneg_left (hlog_sq.trans hharm) hYpos
  linarith

-- ============================================================================
-- SECTION 4: STIRLING-SCALED EXPONENTIAL LAW & UNIVERSAL `GRH52a.1` THEOREM
-- ============================================================================

lemma exp_k_log_ratio_sandwich (A c₁ c₂ : ℝ) (hc1 : 0 < c₁) :
    ∃ C_lo C_hi : ℝ, 0 < C_lo ∧ 0 < C_hi ∧
      ∀ (D : ℕ), Real.exp ((2 * (1 + |c₂|) + 2) / c₁ + 1) ≤ (D : ℝ) →
        let T := c₁ * Real.log (D : ℝ) + c₂
        let k := Nat.ceil (c₁ * Real.log (D : ℝ))
        1 ≤ k ∧ 0 < T ∧
        C_lo * (D : ℝ) ^ (c₁ * A) ≤ (Real.exp A * T / (k : ℝ)) ^ k ∧
        (Real.exp A * T / (k : ℝ)) ^ k ≤ C_hi * (D : ℝ) ^ (c₁ * A) := by
  refine ⟨Real.exp (-(|A| + 2 * (1 + |c₂|))), Real.exp (|A| + 2 * (1 + |c₂|)),
    Real.exp_pos _, Real.exp_pos _, fun D hD => ?_⟩
  dsimp only
  set L : ℝ := Real.log (D : ℝ)
  have hL_ge : (2 * (1 + |c₂|) + 2) / c₁ + 1 ≤ L := by
    rw [Real.le_log_iff_exp_le]
    · exact hD
    · exact lt_of_lt_of_le (Real.exp_pos _) hD
  have hc1L_main : 2 * (1 + |c₂|) + 2 ≤ c₁ * L := by
    have h1 : (2 * (1 + |c₂|) + 2) / c₁ ≤ L := by linarith
    have h2 := (div_le_iff₀ hc1).mp h1
    linarith [mul_comm L c₁]
  have hc1L : 2 ≤ c₁ * L := by linarith [abs_nonneg c₂]
  have hT_pos : 0 < c₁ * L + c₂ := by
    have : -c₂ ≤ |c₂| := neg_le_abs c₂
    linarith
  set k := Nat.ceil (c₁ * L)
  have hk_ge : c₁ * L ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < c₁ * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk1 : 1 ≤ k := by
    have hgt1 : (1 : ℝ) < (k : ℝ) := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast lt_trans zero_lt_one hgt1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set r : ℝ := (c₁ * L + c₂) / (k : ℝ)
  have hr_pos : 0 < r := div_pos hT_pos hk_pos
  have hr_abs : |r - 1| ≤ (1 + |c₂|) / (k : ℝ) := by
    have heq : r - 1 = (c₁ * L - (k : ℝ) + c₂) / (k : ℝ) := by
      dsimp only [r]; field_simp [hk_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hk_pos]
    refine div_le_div_of_nonneg_right ?_ hk_pos.le
    have habs1 : |c₁ * L - (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (abs_add_le _ _).trans (add_le_add habs1 (le_refl _))
  have hk_big : 2 * (1 + |c₂|) ≤ (k : ℝ) := by linarith
  have hr_half : |r - 1| ≤ 1 / 2 := by
    have h1 : (1 + |c₂|) / (k : ℝ) ≤ 1 / 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
    exact hr_abs.trans h1
  have hr_lo : 1 / 2 ≤ r := by linarith [(abs_le.mp hr_half).1]
  have hlogr : |Real.log r| ≤ 2 * |r - 1| := by
    rw [abs_le]
    have hup : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
    have hdn : -(Real.log r) ≤ (1 - r) / r := by
      rw [← Real.log_inv]
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
      have heq : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr_pos.ne']
      linarith
    have hdn2 : (1 - r) / r ≤ 2 * |r - 1| := by
      calc (1 - r) / r ≤ |r - 1| / r := div_le_div_of_nonneg_right (by linarith [neg_le_abs (r - 1), show -(r - 1) = 1 - r by ring]) hr_pos.le
        _ ≤ |r - 1| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hr_lo
        _ = 2 * |r - 1| := by ring
    exact ⟨by linarith, le_trans hup (by linarith [le_abs_self (r - 1), abs_nonneg (r - 1)])⟩
  have hklogr : |(k : ℝ) * Real.log r| ≤ 2 * (1 + |c₂|) := by
    rw [abs_mul, abs_of_pos hk_pos]
    calc (k : ℝ) * |Real.log r| ≤ (k : ℝ) * (2 * ((1 + |c₂|) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (hlogr.trans (by linarith)) hk_pos.le
      _ = 2 * (1 + |c₂|) := by field_simp [hk_pos.ne']
  have hkA : |(k : ℝ) * A - c₁ * L * A| ≤ |A| := by
    rw [show (k : ℝ) * A - c₁ * L * A = ((k : ℝ) - c₁ * L) * A by ring, abs_mul]
    have h1 : |(k : ℝ) - c₁ * L| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg A]
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hD
  have hbase_pos : 0 < Real.exp A * (c₁ * L + c₂) / (k : ℝ) := by positivity
  have hlog_lhs : Real.log ((Real.exp A * (c₁ * L + c₂) / (k : ℝ)) ^ k) =
      (k : ℝ) * A + (k : ℝ) * Real.log r := by
    rw [Real.log_pow, show Real.exp A * (c₁ * L + c₂) / (k : ℝ) = Real.exp A * r by dsimp only [r]; ring,
      Real.log_mul (Real.exp_pos A).ne' hr_pos.ne', Real.log_exp]
    ring
  have hlog_rhs : Real.log ((D : ℝ) ^ (c₁ * A)) = c₁ * L * A := by
    rw [Real.log_rpow hD_pos]; dsimp only [L]; ring
  have hdiff_abs : |Real.log ((Real.exp A * (c₁ * L + c₂) / (k : ℝ)) ^ k) - Real.log ((D : ℝ) ^ (c₁ * A))| ≤
      |A| + 2 * (1 + |c₂|) := by
    rw [hlog_lhs, hlog_rhs]
    have h1 : (k : ℝ) * A + (k : ℝ) * Real.log r - c₁ * L * A =
        ((k : ℝ) * A - c₁ * L * A) + (k : ℝ) * Real.log r := by ring
    rw [h1]
    exact (abs_add_le _ _).trans (add_le_add hkA hklogr)
  have hbd := abs_le.mp hdiff_abs
  refine ⟨hk1, hT_pos, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (pow_pos hbase_pos k),
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hD_pos _).ne', Real.log_exp]
    linarith
  · rw [← Real.log_le_log_iff (pow_pos hbase_pos k) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hD_pos _).ne', Real.log_exp]
    linarith

lemma debit_series_summable (k : ℕ) {x : ℝ} (hx : 0 < x) (a : ℕ → ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n ∧ a n ≤ (n.divisors.card : ℝ)) :
    Summable (fun n : ℕ => (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
      (scalarKernelF k (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k)) := by
  have hmaj := (tsum_tau_div_rpow_le_sq (by norm_num : (1 : ℝ) < 5 / 2)).1
  set C : ℝ := ((2 / Real.exp 1) ^ (2 : ℝ) / (2 : ℝ) ^ k) * x ^ (-2 : ℝ) / (2 : ℝ) ^ k
  refine Summable.of_nonneg_of_le (fun n => by
    have hnn := (ha (n + 1) (Nat.succ_pos n)).1
    have hkn := scalarKernelF_nonneg (k := k) (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * x)
    positivity) (fun n => ?_) (hmaj.mul_left C)
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hkmaj := iterErfcR_power_majorant_all_delta k (δ := 2) (y := Real.sqrt (((n + 1 : ℕ) : ℝ) * x))
    (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hsq : (Real.sqrt (((n + 1 : ℕ) : ℝ) * x)) ^ 2 = ((n + 1 : ℕ) : ℝ) * x := Real.sq_sqrt (by positivity)
  have hrp : (((n + 1 : ℕ) : ℝ) * x) ^ (-2 : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * x ^ (-2 : ℝ) := by
    rw [Real.mul_rpow hn_pos.le hx.le]
  have hFk : scalarKernelF k (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k ≤
      C * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    change CompletePrimeExIteratedTowerEngine.iterErfcR k (Real.sqrt (((n + 1 : ℕ) : ℝ) * x)) / (2 : ℝ) ^ k ≤
      C * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
    rw [hsq, hrp] at hkmaj
    calc CompletePrimeExIteratedTowerEngine.iterErfcR k (Real.sqrt (((n + 1 : ℕ) : ℝ) * x)) / (2 : ℝ) ^ k
        ≤ (((2 / Real.exp 1) ^ (2 : ℝ) / (2 : ℝ) ^ k) * (((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * x ^ (-2 : ℝ))) / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_right hkmaj (by positivity)
      _ = C * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by dsimp only [C]; ring
  have hsqrt_eq : (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) =
      ((n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
    congr 1; norm_num
  have ha_le : a (n + 1) ≤ ((n + 1).divisors.card : ℝ) := (ha (n + 1) (Nat.succ_pos n)).2
  calc (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (scalarKernelF k (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k)
      ≤ (((n + 1).divisors.card : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (C * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right ha_le (by positivity)) hFk (by
            have hkn := scalarKernelF_nonneg (k := k) (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * x); positivity) (by positivity)
    _ = C * (((n + 1).divisors.card : ℝ) * ((1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ))) := by
          rw [div_eq_mul_inv]; ring
    _ = C * (((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by rw [hsqrt_eq]

end

end

end ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveDepthStirlingAndKernelPrelims
