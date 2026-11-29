module

public import RiemannHypothesis.Research.AdaptiveDepthStirlingAndKernelPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveDepthDebitScalingEngine

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ScalarKernelGammaAndMlrCrossingEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveDepthStirlingAndKernelPrelims

@[expose] public section

/-!
# `GRH52a` Part 1 — Universal Adaptive-Depth Debit Boundary `D^{ψ(c)} / √(log D)` & Cross-Pven Hierarchy

Imports `AdaptiveDepthStirlingAndKernelPrelims` (`< 830`L companion) and proves the all-scale,
all-media adaptive-depth theorem `adaptiveDepth_normalizedDebit_scaling_and_lowSide_sharpness`:
1. `psiAdaptive c = -1/4 + c*(1 - log(4c))` properties + two-sided Stirling `factorial_stirling_twoSided`;
2. High-depth universal scaling `L*_{a,⌈c log D⌉} ≍ D^{ψ(c)} / √(log D)` for all `c > 1/4` and all `0 ≤ a ≤ τ`;
3. Low-side `a = τ` divergence `c_tau * √(log D) ≤ L*_{τ,⌈c log D⌉}` for `0 < c < 1/4`;
4. Cross-Pven wheel strict monotonicity `C_o < C_{W_2} < C_{W_3} < C_{W_5} < C_{W_7}`.
-/

noncomputable section

private lemma sqrt_two_pi_div_sqrt (D : ℕ) (hD : 0 < (D : ℝ)) :
    Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ)) = Real.sqrt (2 * Real.pi) * (D : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (Real.sqrt (D : ℝ)),
    Real.sqrt_eq_rpow (D : ℝ), ← Real.rpow_mul hD.le, div_eq_mul_inv,
    ← Real.rpow_neg hD.le]
  norm_num

private lemma adaptiveDepth_lowSide_tau_divergence (C_a c : ℝ) (hCa : 0 < C_a) (hc0 : 0 < c)
    (hc14 : c < 1 / 4) :
    ∃ c_tau : ℝ, 0 < c_tau ∧
      ∀ᶠ D : ℕ in atTop,
        let x := 2 * Real.pi / Real.sqrt (D : ℝ)
        let k := Nat.ceil (c * Real.log (D : ℝ))
        c_tau * Real.sqrt (Real.log (D : ℝ)) ≤
          normalizedAdaptiveDebit C_a x (fun n => (n.divisors.card : ℝ)) k := by
  set e_y := 1 / 2 - 2 * c
  have he_y : 0 < e_y := by dsimp only [e_y]; linarith
  obtain ⟨B_lo, _, hBlo_pos, _, hst_all⟩ :=
    exp_k_log_ratio_sandwich 1 c (-Real.log (4 * Real.pi) / 2) hc0
  set th1 := Real.exp ((2 * (1 + |(-Real.log (4 * Real.pi) / 2)|) + 2) / c + 1)
  set th2 := (32 : ℝ) ^ (1 / e_y) + 1
  set th3 := (4 * Real.pi * Real.exp 1) ^ (1 / (2 * c)) + 1
  set th4 := Real.exp (2 * (Real.log 2 + 1) / e_y + 2 / c + 4)
  set E_tau := max th1 (max th2 (max th3 th4))
  set c_tau := C_a * Real.sqrt (2 * Real.pi) * (1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
    (B_lo / (Real.exp 1 * Real.sqrt (2 * c))) * (1 / 8) * (e_y / 2)
  refine ⟨c_tau, by positivity, ?_⟩
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt E_tau
  refine eventually_atTop.mpr ⟨max D₀ 16, fun D hD => ?_⟩
  dsimp only
  have hD_E : E_tau < (D : ℝ) := lt_of_lt_of_le hD₀ (by exact_mod_cast le_trans (le_max_left _ _) hD)
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD_E.le
  set x := 2 * Real.pi / Real.sqrt (D : ℝ)
  set k := Nat.ceil (c * Real.log (D : ℝ))
  have hx_pos : 0 < x := by positivity [Real.pi_pos]
  have hD_st : th1 ≤ (D : ℝ) := le_trans (le_max_left _ _) hD_E.le
  obtain ⟨hk1, hT2_pos, hst_lo, _⟩ := hst_all D hD_st
  have hD32 : (32 : ℝ) ≤ (D : ℝ) ^ e_y := by
    have h1 : (32 : ℝ) ^ (1 / e_y) ≤ (D : ℝ) :=
      le_trans (le_trans (le_max_left th2 _) (le_max_right th1 _)) hD_E.le |> fun h => by linarith [h]
    have h2 := Real.rpow_le_rpow (by positivity) h1 he_y.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel he_y.ne', Real.rpow_one] at h2
  have hD_4pie : 4 * Real.pi * Real.exp 1 ≤ (D : ℝ) ^ (2 * c) := by
    have h1 : (4 * Real.pi * Real.exp 1) ^ (1 / (2 * c)) ≤ (D : ℝ) :=
      le_trans (le_trans (le_max_left th3 th4) (le_trans (le_max_right th2 _) (le_max_right th1 _))) hD_E.le |> fun h => by linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 2 * c)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 2 * c ≠ 0), Real.rpow_one] at h2
  have hL_ge : 2 * (Real.log 2 + 1) / e_y + 2 / c + 4 ≤ Real.log (D : ℝ) :=
    (Real.le_log_iff_exp_le hD_pos).mpr
      (le_trans (le_trans (le_max_right th3 th4) (le_trans (le_max_right th2 _) (le_max_right th1 _))) hD_E.le)
  have hL_pos : 0 < Real.log (D : ℝ) := by
    linarith [show 0 ≤ 2 * (Real.log 2 + 1) / e_y by positivity, show 0 ≤ 2 / c by positivity]
  set Y : ℕ := Nat.floor ((D : ℝ) ^ e_y)
  have hY_ge31 : (31 : ℝ) ≤ (Y : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((D : ℝ) ^ e_y)
    linarith
  have hY16 : 16 ≤ Y := by
    have h1 : (16 : ℝ) ≤ (Y : ℝ) := by linarith
    exact_mod_cast h1
  have hY_ub : (Y : ℝ) ≤ (D : ℝ) ^ e_y := Nat.floor_le (by positivity)
  have hY_lb : (1 / 2 : ℝ) * (D : ℝ) ^ e_y ≤ (Y : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((D : ℝ) ^ e_y)
    linarith
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by lia : 1 ≤ Y)
  have hnx_bound : ∀ n ∈ Finset.Icc Y (2 * Y),
      (n : ℝ) * x ≤ Real.exp (-1) ∧
      c * Real.log (D : ℝ) + (-Real.log (4 * Real.pi) / 2) ≤ Real.log (1 / ((n : ℝ) * x)) / 2 := fun n hn => by
    have hnY : (n : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have h1 : (n : ℝ) * x ≤ 2 * (D : ℝ) ^ e_y * (2 * Real.pi / Real.sqrt (D : ℝ)) := by
      have hxnn : 0 ≤ x := hx_pos.le
      exact (mul_le_mul_of_nonneg_right hnY hxnn).trans (mul_le_mul_of_nonneg_right (by linarith) hxnn)
    have h2 : 2 * (D : ℝ) ^ e_y * (2 * Real.pi / Real.sqrt (D : ℝ)) = 4 * Real.pi * (D : ℝ) ^ (-(2 * c)) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hD_pos.le]
      have hex : (D : ℝ) ^ e_y * (D : ℝ) ^ (-(1 / 2 : ℝ)) = (D : ℝ) ^ (-(2 * c)) := by
        rw [← Real.rpow_add hD_pos]; congr 1; dsimp only [e_y]; ring
      calc 2 * (D : ℝ) ^ e_y * (2 * Real.pi * (D : ℝ) ^ (-(1 / 2 : ℝ)))
          = 4 * Real.pi * ((D : ℝ) ^ e_y * (D : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = 4 * Real.pi * (D : ℝ) ^ (-(2 * c)) := by rw [hex]
    have h3 : 4 * Real.pi * (D : ℝ) ^ (-(2 * c)) ≤ Real.exp (-1) := by
      rw [Real.rpow_neg hD_pos.le, Real.exp_neg, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
      calc 4 * Real.pi = 4 * Real.pi * Real.exp 1 * (Real.exp 1)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos 1).ne', mul_one]
        _ ≤ (D : ℝ) ^ (2 * c) * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_right hD_4pie (by positivity)
        _ = (Real.exp 1)⁻¹ * (D : ℝ) ^ (2 * c) := by ring
    have hnx_le : (n : ℝ) * x ≤ Real.exp (-1) := h1.trans (h2 ▸ h3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; lia : 1 ≤ n)
    have hinv_ge : (D : ℝ) ^ (2 * c) / (4 * Real.pi) ≤ 1 / ((n : ℝ) * x) := by
      have h12 : (n : ℝ) * x ≤ 4 * Real.pi * (D : ℝ) ^ (-(2 * c)) := h1.trans h2.le
      rw [Real.rpow_neg hD_pos.le] at h12
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (D : ℝ) ^ (2 * c) * ((n : ℝ) * x) ≤ (D : ℝ) ^ (2 * c) * (4 * Real.pi * ((D : ℝ) ^ (2 * c))⁻¹) :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = 4 * Real.pi := by field_simp [(Real.rpow_pos_of_pos hD_pos _).ne']
    have hlog_ge := Real.log_le_log (by positivity) hinv_ge
    rw [Real.log_div (Real.rpow_pos_of_pos hD_pos _).ne' (by positivity), Real.log_rpow hD_pos] at hlog_ge
    refine ⟨hnx_le, ?_⟩
    linarith
  have hbase_tau : B_lo / (Real.exp 1 * Real.sqrt (2 * c)) * ((D : ℝ) ^ c / Real.sqrt (Real.log (D : ℝ))) ≤
      ((c * Real.log (D : ℝ) + (-Real.log (4 * Real.pi) / 2)) ^ k / (Nat.factorial k : ℝ)) := by
    have h1 : Real.exp 1 * (c * Real.log (D : ℝ) + (-Real.log (4 * Real.pi) / 2)) / (k : ℝ) =
        (c * Real.log (D : ℝ) + (-Real.log (4 * Real.pi) / 2)) / ((k : ℝ) / Real.exp 1) := by
      have hk_nz : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk_nz]
    rw [h1, div_pow] at hst_lo
    have hDc : (D : ℝ) ^ (c * (1 : ℝ)) = (D : ℝ) ^ c := by rw [mul_one]
    rw [hDc] at hst_lo
    obtain ⟨_, hf_hi⟩ := factorial_stirling_twoSided k hk1
    have hk_le_2cL : (k : ℝ) ≤ 2 * c * Real.log (D : ℝ) := by
      have hk_lt : (k : ℝ) < c * Real.log (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2c : 2 / c ≤ Real.log (D : ℝ) := by linarith [show 0 ≤ 2 * (Real.log 2 + 1) / e_y by positivity]
      have hmul := mul_le_mul_of_nonneg_left h2c hc0.le
      rw [mul_div_cancel₀ _ hc0.ne'] at hmul
      linarith
    have hsqrt_k_hi : Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * c) * Real.sqrt (Real.log (D : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hk_le_2cL
    have hdiv_le : ((c * Real.log (D : ℝ) + (-Real.log (4 * Real.pi) / 2)) ^ k / ((k : ℝ) / Real.exp 1) ^ k) /
          (Real.exp 1 * Real.sqrt (k : ℝ)) ≤
        (c * Real.log (D : ℝ) + (-Real.log (4 * Real.pi) / 2)) ^ k / (Nat.factorial k : ℝ) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (pow_nonneg hT2_pos.le k) (by positivity) (by linarith)
    have hden_le : Real.exp 1 * Real.sqrt (k : ℝ) ≤ Real.exp 1 * Real.sqrt (2 * c) * Real.sqrt (Real.log (D : ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_k_hi (Real.exp_pos 1).le
    have h0 : B_lo * (D : ℝ) ^ c / (Real.exp 1 * Real.sqrt (2 * c) * Real.sqrt (Real.log (D : ℝ))) ≤
        ((c * Real.log (D : ℝ) + (-Real.log (4 * Real.pi) / 2)) ^ k / ((k : ℝ) / Real.exp 1) ^ k) /
          (Real.exp 1 * Real.sqrt (k : ℝ)) :=
      div_le_div₀ (by positivity) hst_lo (by positivity) hden_le
    calc B_lo / (Real.exp 1 * Real.sqrt (2 * c)) * ((D : ℝ) ^ c / Real.sqrt (Real.log (D : ℝ)))
        = B_lo * (D : ℝ) ^ c / (Real.exp 1 * Real.sqrt (2 * c) * Real.sqrt (Real.log (D : ℝ))) := by ring
      _ ≤ _ := h0.trans hdiv_le
  have ha_tau_bd : ∀ n : ℕ, 1 ≤ n → 0 ≤ (n.divisors.card : ℝ) ∧ (n.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) :=
    fun _ _ => ⟨by positivity, le_refl _⟩
  have hs_sum := debit_series_summable k hx_pos (fun n => (n.divisors.card : ℝ)) ha_tau_bd
  let S_idx : Finset ℕ := (Finset.Icc Y (2 * Y)).image (· - 1)
  have hsum_le : ∑ m ∈ S_idx, ((m + 1).divisors.card : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (scalarKernelF k (((m + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k) ≤
      ∑' m : ℕ, ((m + 1).divisors.card : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (scalarKernelF k (((m + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k) :=
    hs_sum.sum_le_tsum S_idx fun m _ => by
      have := scalarKernelF_nonneg (k := k) (by positivity : 0 < ((m + 1 : ℕ) : ℝ) * x); positivity
  have hsum_eq : ∑ m ∈ S_idx, ((m + 1).divisors.card : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (scalarKernelF k (((m + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k) =
      ∑ n ∈ Finset.Icc Y (2 * Y), (n.divisors.card : ℝ) / Real.sqrt (n : ℝ) *
        (scalarKernelF k ((n : ℝ) * x) / (2 : ℝ) ^ k) := by
    dsimp only [S_idx]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; lia
      rw [Nat.sub_add_cancel hn1]
    · intro a ha b hb hab
      have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; lia
      have hb1 : 1 ≤ b := by have := (Finset.mem_Icc.mp hb).1; lia
      lia
  set pref_tau := (1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
    (B_lo / (Real.exp 1 * Real.sqrt (2 * c)) * ((D : ℝ) ^ c / Real.sqrt (Real.log (D : ℝ))))
  have hterm_ge : ∀ n ∈ Finset.Icc Y (2 * Y),
      (pref_tau / Real.sqrt (2 * (Y : ℝ))) * (n.divisors.card : ℝ) ≤
        (n.divisors.card : ℝ) / Real.sqrt (n : ℝ) * (scalarKernelF k ((n : ℝ) * x) / (2 : ℝ) ^ k) := fun n hn => by
    obtain ⟨hnx_e1, hlog_nx⟩ := hnx_bound n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; lia
    have hnx_pos : 0 < (n : ℝ) * x := by positivity
    have hunit := scalarKernelF_unit_lower k hnx_pos hnx_e1
    have hpow_le : (c * Real.log (D : ℝ) + (-Real.log (4 * Real.pi) / 2)) ^ k ≤
        (Real.log (1 / ((n : ℝ) * x)) / 2) ^ k :=
      pow_le_pow_left₀ hT2_pos.le hlog_nx k
    have hF_ge : pref_tau ≤ scalarKernelF k ((n : ℝ) * x) / (2 : ℝ) ^ k := by
      calc pref_tau
          ≤ (1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
              ((c * Real.log (D : ℝ) + (-Real.log (4 * Real.pi) / 2)) ^ k / (Nat.factorial k : ℝ)) :=
              mul_le_mul_of_nonneg_left hbase_tau (by positivity)
        _ ≤ (1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
              ((Real.log (1 / ((n : ℝ) * x)) / 2) ^ k / (Nat.factorial k : ℝ)) := by
              gcongr
        _ ≤ scalarKernelF k ((n : ℝ) * x) / (2 : ℝ) ^ k := hunit
    have hsr_le : 1 / Real.sqrt (2 * (Y : ℝ)) ≤ 1 / Real.sqrt (n : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp hn).2))
    calc (pref_tau / Real.sqrt (2 * (Y : ℝ))) * (n.divisors.card : ℝ)
        = (n.divisors.card : ℝ) * (1 / Real.sqrt (2 * (Y : ℝ))) * pref_tau := by ring
      _ ≤ (n.divisors.card : ℝ) * (1 / Real.sqrt (n : ℝ)) * (scalarKernelF k ((n : ℝ) * x) / (2 : ℝ) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsr_le (by positivity)) hF_ge (by positivity) (by positivity)
      _ = (n.divisors.card : ℝ) / Real.sqrt (n : ℝ) * (scalarKernelF k ((n : ℝ) * x) / (2 : ℝ) ^ k) := by
          ring
  have htau_tot := sum_tau_Icc_lower Y hY16
  have hsum_tau_bd : (pref_tau / Real.sqrt (2 * (Y : ℝ))) * ((1 / 4 : ℝ) * (Y : ℝ) * Real.log (Y : ℝ)) ≤
      ∑' m : ℕ, ((m + 1).divisors.card : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (scalarKernelF k (((m + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k) := by
    have hs0 : (pref_tau / Real.sqrt (2 * (Y : ℝ))) * ((1 / 4 : ℝ) * (Y : ℝ) * Real.log (Y : ℝ)) ≤
        (pref_tau / Real.sqrt (2 * (Y : ℝ))) * ∑ n ∈ Finset.Icc Y (2 * Y), (n.divisors.card : ℝ) :=
      mul_le_mul_of_nonneg_left htau_tot (by positivity)
    have hs1 : (pref_tau / Real.sqrt (2 * (Y : ℝ))) * ∑ n ∈ Finset.Icc Y (2 * Y), (n.divisors.card : ℝ) ≤
        ∑ n ∈ Finset.Icc Y (2 * Y), (n.divisors.card : ℝ) / Real.sqrt (n : ℝ) *
          (scalarKernelF k ((n : ℝ) * x) / (2 : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_ge
    rw [← hsum_eq] at hs1
    exact hs0.trans (hs1.trans hsum_le)
  have hsqrt_x : Real.sqrt x = Real.sqrt (2 * Real.pi) * (D : ℝ) ^ (-(1 / 4 : ℝ)) :=
    sqrt_two_pi_div_sqrt D hD_pos
  have hY_sqrt_lb : (1 / Real.sqrt 2) * (D : ℝ) ^ (e_y / 2) ≤ Real.sqrt (Y : ℝ) := by
    have h1 : Real.sqrt ((1 / 2 : ℝ) * (D : ℝ) ^ e_y) ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt hY_lb
    rw [Real.sqrt_mul (by norm_num)] at h1
    have h_lhs : (1 / Real.sqrt 2) * (D : ℝ) ^ (e_y / 2) = Real.sqrt (1 / 2 : ℝ) * Real.sqrt ((D : ℝ) ^ e_y) := by
      rw [one_div, one_div, Real.sqrt_inv]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD_pos.le, show e_y * (1 / 2 : ℝ) = e_y / 2 by ring]
    exact h_lhs.symm ▸ h1
  have hY_log_lb : (e_y / 2) * Real.log (D : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 : Real.log ((1 / 2 : ℝ) * (D : ℝ) ^ e_y) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by positivity) hY_lb
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hD_pos _).ne', Real.log_rpow hD_pos,
      show Real.log (1 / 2 : ℝ) = -Real.log 2 from by rw [one_div, Real.log_inv]] at h1
    have h2 : Real.log 2 / e_y ≤ (1 / 2 : ℝ) * Real.log (D : ℝ) := by
      have hrl : 2 * (Real.log 2 + 1) / e_y ≤ Real.log (D : ℝ) := by
        have : 0 ≤ 2 / c := by positivity
        linarith
      have hdiv_split : 2 * (Real.log 2 / e_y) ≤ 2 * (Real.log 2 + 1) / e_y := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) he_y.le
      linarith
    have h3 : Real.log 2 ≤ (e_y / 2) * Real.log (D : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h2 he_y.le
      rw [mul_div_cancel₀ _ he_y.ne'] at hm
      linarith
    linarith
  have hY_div : (Y : ℝ) / Real.sqrt (2 * (Y : ℝ)) = Real.sqrt (Y : ℝ) / Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num)]
    calc (Y : ℝ) / (Real.sqrt 2 * Real.sqrt (Y : ℝ))
        = (Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ)) / (Real.sqrt 2 * Real.sqrt (Y : ℝ)) := by
            rw [Real.mul_self_sqrt hY_pos.le]
      _ = Real.sqrt (Y : ℝ) / Real.sqrt 2 := mul_div_mul_right _ _ (Real.sqrt_pos.mpr hY_pos).ne'
  have hexp_cancel : (D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ) ^ (e_y / 2) * (D : ℝ) ^ c = 1 := by
    rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos,
      show -(1 / 4 : ℝ) + e_y / 2 + c = 0 by dsimp only [e_y]; ring, Real.rpow_zero]
  have hlog_div : Real.log (D : ℝ) / Real.sqrt (Real.log (D : ℝ)) = Real.sqrt (Real.log (D : ℝ)) := by
    conv_lhs => lhs; rw [← Real.mul_self_sqrt hL_pos.le]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hL_pos).ne']
  have hfin : (1 / 8 : ℝ) * (e_y / 2) * (D : ℝ) ^ (e_y / 2) * Real.log (D : ℝ) ≤
      ((Y : ℝ) / Real.sqrt (2 * (Y : ℝ))) * ((1 / 4 : ℝ) * Real.log (Y : ℝ)) := by
    rw [hY_div]
    calc (1 / 8 : ℝ) * (e_y / 2) * (D : ℝ) ^ (e_y / 2) * Real.log (D : ℝ)
        = ((1 / Real.sqrt 2 * (D : ℝ) ^ (e_y / 2)) / Real.sqrt 2) * ((1 / 4 : ℝ) * ((e_y / 2) * Real.log (D : ℝ))) := by
            rw [show (1 / Real.sqrt 2 * (D : ℝ) ^ (e_y / 2)) / Real.sqrt 2 = (1 / (Real.sqrt 2 * Real.sqrt 2)) * (D : ℝ) ^ (e_y / 2) by ring,
              Real.mul_self_sqrt (by norm_num)]; ring
      _ ≤ (Real.sqrt (Y : ℝ) / Real.sqrt 2) * ((1 / 4 : ℝ) * Real.log (Y : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right hY_sqrt_lb (by positivity))
            (mul_le_mul_of_nonneg_left hY_log_lb (by norm_num)) (by positivity) (by positivity)
  have hmul_tot := mul_le_mul_of_nonneg_left hsum_tau_bd (by positivity : 0 ≤ C_a * Real.sqrt x)
  have heq_main : (D : ℝ) ^ (-(1 / 4 : ℝ)) * ((D : ℝ) ^ c / Real.sqrt (Real.log (D : ℝ))) *
      ((D : ℝ) ^ (e_y / 2) * Real.log (D : ℝ)) = Real.sqrt (Real.log (D : ℝ)) := by
    calc (D : ℝ) ^ (-(1 / 4 : ℝ)) * ((D : ℝ) ^ c / Real.sqrt (Real.log (D : ℝ))) *
          ((D : ℝ) ^ (e_y / 2) * Real.log (D : ℝ))
        = ((D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ) ^ (e_y / 2) * (D : ℝ) ^ c) *
            (Real.log (D : ℝ) / Real.sqrt (Real.log (D : ℝ))) := by ring
      _ = 1 * Real.sqrt (Real.log (D : ℝ)) := by rw [hexp_cancel, hlog_div]
      _ = Real.sqrt (Real.log (D : ℝ)) := one_mul _
  calc c_tau * Real.sqrt (Real.log (D : ℝ))
      = (C_a * Real.sqrt (2 * Real.pi)) * (1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
          (B_lo / (Real.exp 1 * Real.sqrt (2 * c))) * (1 / 8) * (e_y / 2) *
          Real.sqrt (Real.log (D : ℝ)) := by dsimp only [c_tau]
    _ = (C_a * (Real.sqrt (2 * Real.pi) * (D : ℝ) ^ (-(1 / 4 : ℝ)))) *
          ((1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
            (B_lo / (Real.exp 1 * Real.sqrt (2 * c)) * ((D : ℝ) ^ c / Real.sqrt (Real.log (D : ℝ))))) *
          ((1 / 8 : ℝ) * (e_y / 2) * (D : ℝ) ^ (e_y / 2) * Real.log (D : ℝ)) := by
          conv_lhs => rw [← heq_main]
          ring
    _ ≤ (C_a * Real.sqrt x) * pref_tau * (((Y : ℝ) / Real.sqrt (2 * (Y : ℝ))) * ((1 / 4 : ℝ) * Real.log (Y : ℝ))) := by
          rw [← hsqrt_x]
          exact mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = (C_a * Real.sqrt x) * ((pref_tau / Real.sqrt (2 * (Y : ℝ))) * ((1 / 4 : ℝ) * (Y : ℝ) * Real.log (Y : ℝ))) := by ring
    _ ≤ normalizedAdaptiveDebit C_a x (fun n => (n.divisors.card : ℝ)) k := hmul_tot

/-- **Adaptive-Depth Sharp Boundary (`D^{ψ(c)} / √(log D)`), Low-Side `a = τ` Divergence
    & Cross-Pven Wheel Hierarchy (`GRH52a.1`):** -/
theorem adaptiveDepth_normalizedDebit_scaling_and_lowSide_sharpness :
    (psiAdaptive (1 / 4 : ℝ) = 0 ∧
      (∀ c : ℝ, 1 / 4 < c → psiAdaptive c < 0) ∧
      StrictAntiOn psiAdaptive (Set.Ici (1 / 4 : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃! c : ℝ, 1 / 4 < c ∧ psiAdaptive c = -ε)) ∧
    (∀ k : ℕ, 1 ≤ k →
      Real.exp (3 / 4 : ℝ) * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤ (Nat.factorial k : ℝ) ∧
      (Nat.factorial k : ℝ) ≤ Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) ∧
    (∀ (C_a : ℝ) (a : ℕ → ℝ) (c : ℝ), 0 < C_a → 1 / 4 < c →
      a 1 = 1 → (∀ n : ℕ, 1 ≤ n → 0 ≤ a n ∧ a n ≤ (n.divisors.card : ℝ)) →
      ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
        ∀ᶠ D : ℕ in atTop,
          let x := 2 * Real.pi / Real.sqrt (D : ℝ)
          let k := Nat.ceil (c * Real.log (D : ℝ))
          c_lo * ((D : ℝ) ^ psiAdaptive c / Real.sqrt (Real.log (D : ℝ))) ≤
            normalizedAdaptiveDebit C_a x a k ∧
          normalizedAdaptiveDebit C_a x a k ≤
            c_hi * ((D : ℝ) ^ psiAdaptive c / Real.sqrt (Real.log (D : ℝ)))) ∧
    (∀ (C_a c : ℝ), 0 < C_a → 0 < c → c < 1 / 4 →
      ∃ c_tau : ℝ, 0 < c_tau ∧
        ∀ᶠ D : ℕ in atTop,
          let x := 2 * Real.pi / Real.sqrt (D : ℝ)
          let k := Nat.ceil (c * Real.log (D : ℝ))
          c_tau * Real.sqrt (Real.log (D : ℝ)) ≤
            normalizedAdaptiveDebit C_a x (fun n => (n.divisors.card : ℝ)) k) ∧
    (Real.sqrt Real.pi / 2 = pvenWheelDebitFactor ∅ ∧
      pvenWheelDebitFactor ∅ < pvenWheelDebitFactor {2} ∧
      pvenWheelDebitFactor {2} < pvenWheelDebitFactor {2, 3} ∧
      pvenWheelDebitFactor {2, 3} < pvenWheelDebitFactor {2, 3, 5} ∧
      pvenWheelDebitFactor {2, 3, 5} < pvenWheelDebitFactor {2, 3, 5, 7}) := by
  refine ⟨psiAdaptive_properties, factorial_stirling_twoSided, ?_, ?_, ?_⟩
  · intro C_a a c hCa hc ha1 ha_bd
    set M_int : ℕ := Nat.ceil (8 * c)
    have hM_ge : 8 * c ≤ (M_int : ℝ) := Nat.le_ceil _
    have hc_pos : 0 < c := by linarith
    obtain ⟨B_lo, B_hi, hBlo_pos, hBhi_pos, hst_all⟩ :=
      exp_k_log_ratio_sandwich (1 - Real.log (4 * c)) c (-2 * c * Real.log (2 * Real.pi)) hc_pos
    set th1 := Real.exp ((2 * (1 + |(-2 * c * Real.log (2 * Real.pi))|) + 2) / c + 1)
    set th2 := (2 * Real.pi * Real.exp 1) ^ 2 + 1
    set th3 := Real.exp (max (4 * Real.log (2 * Real.pi) + 4) (2 / c + 4))
    set E_th := max th1 (max th2 th3)
    have hIc_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) := by
      have hi := integrableOn_rpow_sub_half_add_nat_exp M_int
      have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun u hu => lt_of_lt_of_le zero_lt_one hu.1
      have hmin : (1 / Real.exp 2 : ℝ) ≤ ∫ u in Set.Icc (1 : ℝ) 2, (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) := by
        have hcon : ∫ _ in Set.Icc (1 : ℝ) 2, (1 / Real.exp 2 : ℝ) ≤
            ∫ u in Set.Icc (1 : ℝ) 2, (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (hi.mono_set hsub) measurableSet_Icc fun u hu => ?_
          have hu1 : 1 ≤ u := hu.1
          have hpow1 : 1 ≤ u ^ M_int := one_le_pow₀ hu1
          have hrnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hu1).le _
          have hexp1 : 1 / Real.exp 2 ≤ Real.exp (-u) := by
            rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith [hu.2])
          calc 1 / Real.exp 2 = 1 * (1 / Real.exp 2) := (one_mul _).symm
            _ ≤ (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) :=
                mul_le_mul (by linarith) hexp1 (by positivity) (by positivity)
        have hvol : ∫ _ in Set.Icc (1 : ℝ) 2, (1 / Real.exp 2 : ℝ) = 1 / Real.exp 2 := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
            intervalIntegral.integral_const, smul_eq_mul]
          norm_num
        linarith
      have hset : ∫ u in Set.Icc (1 : ℝ) 2, (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) ≤
          ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u) :=
        setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
          mul_nonneg (add_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _)
            (pow_nonneg (Set.mem_Ioi.mp hu).le _)) (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hu => hsub hu)
      linarith [show (0 : ℝ) < 1 / Real.exp 2 by positivity]
    obtain ⟨hs_zeta, htsum_tau⟩ := tsum_tau_div_rpow_le_sq (show 1 < (1 : ℝ) + (c - 1 / 4) by linarith)
    set I_c := ∫ u in Set.Ioi (0 : ℝ), (u ^ (-(1 / 2 : ℝ)) + u ^ M_int) * Real.exp (-u)
    set Z_c := (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + (c - 1 / 4)))) ^ 2
    set c_lo := C_a * Real.sqrt (2 * Real.pi) * (1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
      (B_lo / (Real.exp 1 * Real.sqrt (2 * c)))
    set c_hi := C_a * Real.sqrt (2 * Real.pi) * (I_c * max 1 Z_c / Real.sqrt Real.pi) *
      (B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c))
    refine ⟨c_lo, c_hi, by positivity, by positivity, ?_⟩
    obtain ⟨D₀, hD₀⟩ := exists_nat_gt E_th
    refine eventually_atTop.mpr ⟨max D₀ 16, fun D hD => ?_⟩
    dsimp only
    have hD_E : E_th < (D : ℝ) := lt_of_lt_of_le hD₀ (by exact_mod_cast le_trans (le_max_left _ _) hD)
    have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD_E.le
    set x := 2 * Real.pi / Real.sqrt (D : ℝ)
    set k := Nat.ceil (c * Real.log (D : ℝ))
    have hx_pos : 0 < x := by positivity [Real.pi_pos]
    have hx_e1 : x ≤ Real.exp (-1) := by
      have hgt : (2 * Real.pi * Real.exp 1) ^ 2 < (D : ℝ) :=
        lt_of_lt_of_le (by linarith [le_max_left th2 th3]) (le_trans (le_max_right th1 (max th2 th3)) hD_E.le)
      have hsq : 2 * Real.pi * Real.exp 1 < Real.sqrt (D : ℝ) := (Real.lt_sqrt (by positivity)).mpr hgt
      have h1 : 2 * Real.pi / Real.sqrt (D : ℝ) ≤ (Real.exp 1)⁻¹ := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hD_pos), mul_comm (Real.exp 1)⁻¹]
        have h2 := mul_le_mul_of_nonneg_right hsq.le (inv_nonneg.mpr (Real.exp_pos 1).le)
        rwa [mul_inv_cancel_right₀ (Real.exp_pos 1).ne'] at h2
      rwa [← Real.exp_neg] at h1
    have hx1 : x < 1 := lt_of_le_of_lt hx_e1 (Real.exp_lt_one_iff.mpr (by norm_num))
    have hT_eq : Real.log (1 / x) = (1 / 2 : ℝ) * Real.log (D : ℝ) - Real.log (2 * Real.pi) := by
      have hinv : 1 / x = Real.sqrt (D : ℝ) / (2 * Real.pi) := by dsimp only [x]; rw [one_div_div]
      rw [hinv, Real.log_div (Real.sqrt_pos.mpr hD_pos).ne' (by positivity), Real.sqrt_eq_rpow, Real.log_rpow hD_pos]
    have hD_st : th1 ≤ (D : ℝ) := le_trans (le_max_left _ _) hD_E.le
    obtain ⟨hk1, _, hst_lo, hst_hi⟩ := hst_all D hD_st
    have hL_ge : max (4 * Real.log (2 * Real.pi) + 4) (2 / c + 4) ≤ Real.log (D : ℝ) :=
      (Real.le_log_iff_exp_le hD_pos).mpr (le_trans (le_trans (le_max_right th2 th3) (le_max_right th1 _)) hD_E.le)
    have hL_pi : 4 * Real.log (2 * Real.pi) + 4 ≤ Real.log (D : ℝ) := le_trans (le_max_left _ _) hL_ge
    have hL_c : 2 / c + 4 ≤ Real.log (D : ℝ) := le_trans (le_max_right _ _) hL_ge
    have hL_pos : 0 < Real.log (D : ℝ) := by linarith [show 0 ≤ 2 / c by positivity]
    have hT_pos : 0 < Real.log (1 / x) := Real.log_pos ((one_lt_div hx_pos).mpr hx1)
    have hT_half_eq : Real.log (1 / x) / 2 =
        (c * Real.log (D : ℝ) + (-2 * c * Real.log (2 * Real.pi))) / (4 * c) := by
      rw [hT_eq]; field_simp [hc_pos.ne']; ring
    have hbase_eq : Real.exp (1 - Real.log (4 * c)) * (c * Real.log (D : ℝ) + (-2 * c * Real.log (2 * Real.pi))) / (k : ℝ) =
        (Real.log (1 / x) / 2) / ((k : ℝ) / Real.exp 1) := by
      rw [hT_half_eq, Real.exp_sub, Real.exp_log (by positivity)]
      field_simp [hc_pos.ne', (show (k : ℝ) ≠ 0 by positivity)]
    have hk_le_2cL : (k : ℝ) ≤ 2 * c * Real.log (D : ℝ) := by
      have hk_lt : (k : ℝ) < c * Real.log (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : 1 ≤ c * Real.log (D : ℝ) := by
        have h2c : 2 / c ≤ Real.log (D : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left h2c hc_pos.le
        rw [mul_div_cancel₀ _ hc_pos.ne'] at hmul
        linarith
      linarith
    have hk_ge_cL : c * Real.log (D : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hsqrt_k_lo : Real.sqrt (c * Real.log (D : ℝ)) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hk_ge_cL
    have hsqrt_k_hi : Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * c * Real.log (D : ℝ)) := Real.sqrt_le_sqrt hk_le_2cL
    have hsqrt_2c : Real.sqrt (2 * c * Real.log (D : ℝ)) = Real.sqrt (2 * c) * Real.sqrt (Real.log (D : ℝ)) :=
      Real.sqrt_mul (by positivity) _
    have hsqrt_c : Real.sqrt (c * Real.log (D : ℝ)) = Real.sqrt c * Real.sqrt (Real.log (D : ℝ)) :=
      Real.sqrt_mul hc_pos.le _
    obtain ⟨hf_lo, hf_hi⟩ := factorial_stirling_twoSided k hk1
    have hTk_eq : ((Real.log (1 / x) / 2) / ((k : ℝ) / Real.exp 1)) ^ k =
        (Real.log (1 / x) / 2) ^ k / ((k : ℝ) / Real.exp 1) ^ k := div_pow _ _ _
    have hst_main_lo : B_lo / (Real.exp 1 * Real.sqrt (2 * c)) *
          ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))) ≤
        (Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ) := by
      change B_lo * (D : ℝ) ^ (c * (1 - Real.log (4 * c))) ≤
        (Real.exp (1 - Real.log (4 * c)) * (c * Real.log (D : ℝ) + (-2 * c * Real.log (2 * Real.pi))) / (k : ℝ)) ^ k at hst_lo
      rw [hbase_eq, hTk_eq] at hst_lo
      have hdiv_le : ((Real.log (1 / x) / 2) ^ k / ((k : ℝ) / Real.exp 1) ^ k) / (Real.exp 1 * Real.sqrt (k : ℝ)) ≤
          (Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (pow_nonneg (by positivity) k) (by positivity) (by linarith)
      have hden_le : Real.exp 1 * Real.sqrt (k : ℝ) ≤ Real.exp 1 * Real.sqrt (2 * c) * Real.sqrt (Real.log (D : ℝ)) := by
        rw [mul_assoc, ← hsqrt_2c]
        exact mul_le_mul_of_nonneg_left hsqrt_k_hi (Real.exp_pos 1).le
      have h1 : B_lo * (D : ℝ) ^ (c * (1 - Real.log (4 * c))) / (Real.exp 1 * Real.sqrt (2 * c) * Real.sqrt (Real.log (D : ℝ))) ≤
          ((Real.log (1 / x) / 2) ^ k / ((k : ℝ) / Real.exp 1) ^ k) / (Real.exp 1 * Real.sqrt (k : ℝ)) :=
        div_le_div₀ (by positivity) hst_lo (by positivity) hden_le
      calc B_lo / (Real.exp 1 * Real.sqrt (2 * c)) *
            ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ)))
          = B_lo * (D : ℝ) ^ (c * (1 - Real.log (4 * c))) / (Real.exp 1 * Real.sqrt (2 * c) * Real.sqrt (Real.log (D : ℝ))) := by ring
        _ ≤ _ := h1.trans hdiv_le
    have hst_main_hi : (Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ) ≤
        B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
          ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))) := by
      change (Real.exp (1 - Real.log (4 * c)) * (c * Real.log (D : ℝ) + (-2 * c * Real.log (2 * Real.pi))) / (k : ℝ)) ^ k ≤
        B_hi * (D : ℝ) ^ (c * (1 - Real.log (4 * c))) at hst_hi
      rw [hbase_eq, hTk_eq] at hst_hi
      have hdiv_le : (Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ) ≤
          ((Real.log (1 / x) / 2) ^ k / ((k : ℝ) / Real.exp 1) ^ k) / (Real.exp (3 / 4 : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (pow_nonneg (by positivity) k) (by positivity) (by linarith)
      have hden_ge : Real.exp (3 / 4 : ℝ) * Real.sqrt c * Real.sqrt (Real.log (D : ℝ)) ≤
          Real.exp (3 / 4 : ℝ) * Real.sqrt (k : ℝ) := by
        rw [mul_assoc, ← hsqrt_c]
        exact mul_le_mul_of_nonneg_left hsqrt_k_lo (Real.exp_pos (3 / 4 : ℝ)).le
      have h1 : ((Real.log (1 / x) / 2) ^ k / ((k : ℝ) / Real.exp 1) ^ k) / (Real.exp (3 / 4 : ℝ) * Real.sqrt (k : ℝ)) ≤
          B_hi * (D : ℝ) ^ (c * (1 - Real.log (4 * c))) / (Real.exp (3 / 4 : ℝ) * Real.sqrt c * Real.sqrt (Real.log (D : ℝ))) :=
        div_le_div₀ (by positivity) hst_hi (by positivity) hden_ge
      calc (Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ)
          ≤ _ := hdiv_le.trans h1
        _ = B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
              ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))) := by ring
    have hsqrt_x : Real.sqrt x = Real.sqrt (2 * Real.pi) * (D : ℝ) ^ (-(1 / 4 : ℝ)) :=
      sqrt_two_pi_div_sqrt D hD_pos
    have hpsi_pow : (D : ℝ) ^ (-(1 / 4 : ℝ)) * (D : ℝ) ^ (c * (1 - Real.log (4 * c))) = (D : ℝ) ^ psiAdaptive c := by
      rw [← Real.rpow_add hD_pos]; rfl
    have hs_sum := debit_series_summable k hx_pos a ha_bd
    refine ⟨?_, ?_⟩
    · have hterm0 : (a (0 + 1) / Real.sqrt ((0 + 1 : ℕ) : ℝ)) * (scalarKernelF k (((0 + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k) =
          scalarKernelF k x / (2 : ℝ) ^ k := by simp [ha1]
      have hts_ge : scalarKernelF k x / (2 : ℝ) ^ k ≤
          ∑' n : ℕ, (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (scalarKernelF k (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k) := by
        rw [← hterm0]
        exact hs_sum.le_tsum 0 fun m _ => by
          have hm1 := (ha_bd (m + 1) (Nat.succ_pos m)).1
          have hkn := scalarKernelF_nonneg (k := k) (by positivity : 0 < ((m + 1 : ℕ) : ℝ) * x)
          positivity
      have hlow1 := (scalarKernelF_unit_lower k hx_pos hx_e1).trans hts_ge
      have hlow2 := (mul_le_mul_of_nonneg_left hst_main_lo (by positivity)).trans hlow1
      have hmul := mul_le_mul_of_nonneg_left hlow2 (by positivity : 0 ≤ C_a * Real.sqrt x)
      calc c_lo * ((D : ℝ) ^ psiAdaptive c / Real.sqrt (Real.log (D : ℝ)))
          = C_a * (Real.sqrt (2 * Real.pi) * (D : ℝ) ^ (-(1 / 4 : ℝ))) *
              ((1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
                (B_lo / (Real.exp 1 * Real.sqrt (2 * c)) *
                  ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))))) := by
              rw [← hpsi_pow]; dsimp only [c_lo]; ring
        _ = C_a * Real.sqrt x * ((1 / (Real.sqrt 2 * Real.exp 2 * Real.sqrt Real.pi)) *
              (B_lo / (Real.exp 1 * Real.sqrt (2 * c)) *
                ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))))) := by rw [← hsqrt_x]
        _ ≤ normalizedAdaptiveDebit C_a x a k := hmul
    · -- Upper bound: T >= (1/4) log D => k/T <= 8c <= M_int, and T <= (1/2) log D => 1/2 + k/T >= 1 + (c - 1/4)
      have hT_ge : (1 / 4 : ℝ) * Real.log (D : ℝ) ≤ Real.log (1 / x) := by rw [hT_eq]; linarith
      have hT_le : Real.log (1 / x) ≤ (1 / 2 : ℝ) * Real.log (D : ℝ) := by
        have hpi1 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
        rw [hT_eq]; linarith
      have halpha_ub : (k : ℝ) / Real.log (1 / x) ≤ (M_int : ℝ) := by
        have h1 : (k : ℝ) / Real.log (1 / x) ≤ (2 * c * Real.log (D : ℝ)) / ((1 / 4 : ℝ) * Real.log (D : ℝ)) :=
          div_le_div₀ (by positivity) hk_le_2cL (by positivity) hT_ge
        have h2 : (2 * c * Real.log (D : ℝ)) / ((1 / 4 : ℝ) * Real.log (D : ℝ)) = 8 * c := by
          field_simp [hL_pos.ne']; ring
        linarith [h1, h2, hM_ge]
      have halpha_lb : (1 / 2 : ℝ) + (c - 1 / 4) ≤ (k : ℝ) / Real.log (1 / x) := by
        have h1 : (c * Real.log (D : ℝ)) / ((1 / 2 : ℝ) * Real.log (D : ℝ)) ≤ (k : ℝ) / Real.log (1 / x) :=
          div_le_div₀ (by positivity) hk_ge_cL hT_pos hT_le
        have h2 : (c * Real.log (D : ℝ)) / ((1 / 2 : ℝ) * Real.log (D : ℝ)) = 2 * c := by
          field_simp [hL_pos.ne']
        linarith
      set pref := (Real.log (1 / x) / 2) ^ k / ((Nat.factorial k : ℝ) * Real.sqrt Real.pi)
      have hterm_ub : ∀ n : ℕ, (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (scalarKernelF k (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k) ≤
          (pref * I_c) * (((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + (c - 1 / 4)))) := fun n => by
        have hn_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hF_up := scalarKernelF_exp_upper hk1 (Nat.succ_pos n) hx_pos hx1 halpha_ub
        dsimp only at hF_up
        have ha_hi := (ha_bd (n + 1) (Nat.succ_pos n)).2
        have ha_lo := (ha_bd (n + 1) (Nat.succ_pos n)).1
        have hrp_le : ((n + 1 : ℕ) : ℝ) ^ (-((k : ℝ) / Real.log (1 / x))) ≤
            ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (c - 1 / 4))) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        have h1 : (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (scalarKernelF k (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k) ≤
            (((n + 1).divisors.card : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
              (pref * ((n + 1 : ℕ) : ℝ) ^ (-((k : ℝ) / Real.log (1 / x))) * I_c) :=
          mul_le_mul (div_le_div_of_nonneg_right ha_hi (by positivity)) hF_up
            (by have := scalarKernelF_nonneg (k := k) (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * x); positivity) (by positivity)
        have hsq_eq : (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (c - 1 / 4))) =
            ((n + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + (c - 1 / 4))) := by
          rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
          congr 1; ring
        calc (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (scalarKernelF k (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k)
            ≤ (((n + 1).divisors.card : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
                (pref * ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (c - 1 / 4))) * I_c) := by
                refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrp_le (by positivity)) (by positivity)) (by positivity))
          _ = (pref * I_c) * (((n + 1).divisors.card : ℝ) *
                ((1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) + (c - 1 / 4))))) := by
                rw [div_eq_mul_inv]; ring
          _ = (pref * I_c) * (((n + 1).divisors.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-((1 : ℝ) + (c - 1 / 4)))) := by
                rw [hsq_eq]
      have hts_le : ∑' n : ℕ, (a (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (scalarKernelF k (((n + 1 : ℕ) : ℝ) * x) / (2 : ℝ) ^ k) ≤
          (pref * I_c) * Z_c := by
        have h1 := Summable.tsum_le_tsum hterm_ub hs_sum (hs_zeta.mul_left (pref * I_c))
        rw [tsum_mul_left] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left htsum_tau (by positivity))
      have hpref_le : pref * I_c * Z_c ≤ (I_c * max 1 Z_c / Real.sqrt Real.pi) *
          (B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
            ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ)))) := by
        have hpref_eq : pref = ((Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ)) / Real.sqrt Real.pi := by
          dsimp only [pref]; rw [div_div]
        have hz_le : Z_c ≤ max 1 Z_c := le_max_right 1 Z_c
        calc pref * I_c * Z_c ≤ pref * I_c * max 1 Z_c :=
              mul_le_mul_of_nonneg_left hz_le (by positivity)
          _ = (I_c * max 1 Z_c / Real.sqrt Real.pi) * ((Real.log (1 / x) / 2) ^ k / (Nat.factorial k : ℝ)) := by
              rw [hpref_eq]; ring
          _ ≤ (I_c * max 1 Z_c / Real.sqrt Real.pi) *
                (B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
                  ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ)))) :=
              mul_le_mul_of_nonneg_left hst_main_hi (by positivity)
      have hmul := mul_le_mul_of_nonneg_left (hts_le.trans hpref_le) (by positivity : 0 ≤ C_a * Real.sqrt x)
      calc normalizedAdaptiveDebit C_a x a k
          ≤ C_a * Real.sqrt x * ((I_c * max 1 Z_c / Real.sqrt Real.pi) *
              (B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
                ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))))) := hmul
        _ = C_a * (Real.sqrt (2 * Real.pi) * (D : ℝ) ^ (-(1 / 4 : ℝ))) *
              ((I_c * max 1 Z_c / Real.sqrt Real.pi) *
                (B_hi / (Real.exp (3 / 4 : ℝ) * Real.sqrt c) *
                  ((D : ℝ) ^ (c * (1 - Real.log (4 * c))) / Real.sqrt (Real.log (D : ℝ))))) := by rw [hsqrt_x]
        _ = c_hi * ((D : ℝ) ^ psiAdaptive c / Real.sqrt (Real.log (D : ℝ))) := by
              rw [← hpsi_pow]; dsimp only [c_hi]; ring
  · exact adaptiveDepth_lowSide_tau_divergence
  · have h0 : pvenWheelDebitFactor ∅ = Real.sqrt Real.pi / 2 := by simp [pvenWheelDebitFactor]
    have hW2 : pvenWheelDebitFactor {2} = (Real.sqrt Real.pi / 2) * (4 / 3) := by
      simp [pvenWheelDebitFactor]; norm_num; ring
    have hW3 : pvenWheelDebitFactor {2, 3} = (Real.sqrt Real.pi / 2) * (3 / 2) := by
      rw [pvenWheelDebitFactor, Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num; ring
    have hW5 : pvenWheelDebitFactor {2, 3, 5} = (Real.sqrt Real.pi / 2) * (25 / 16) := by
      rw [pvenWheelDebitFactor, Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
        Finset.prod_singleton]; norm_num; ring
    have hW7 : pvenWheelDebitFactor {2, 3, 5, 7} = (Real.sqrt Real.pi / 2) * (1225 / 768) := by
      rw [pvenWheelDebitFactor, Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
        Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num; ring
    have hpi_pos : 0 < Real.sqrt Real.pi / 2 := by positivity
    refine ⟨h0.symm, ?_, ?_, ?_, ?_⟩
    · rw [h0, hW2]; exact lt_mul_of_one_lt_right hpi_pos (by norm_num)
    · rw [hW2, hW3]; exact mul_lt_mul_of_pos_left (by norm_num) hpi_pos
    · rw [hW3, hW5]; exact mul_lt_mul_of_pos_left (by norm_num) hpi_pos
    · rw [hW5, hW7]; exact mul_lt_mul_of_pos_left (by norm_num) hpi_pos

end

end

#print axioms adaptiveDepth_normalizedDebit_scaling_and_lowSide_sharpness

end ExactFlickerTheorem.RiemannHypothesis.Research.AdaptiveDepthDebitScalingEngine