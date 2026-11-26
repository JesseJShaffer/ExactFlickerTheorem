module

public import RiemannHypothesis.Research.CoupledDirichletIteratedDerivEngine
public import RiemannHypothesis.Research.DeuringHeilbronnMarginEngine
public import RiemannHypothesis.Research.TuranPowerSumAndBorelDensityEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnLinnikTuranEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.TuranPowerSumAndBorelDensityEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CoupledDirichletIteratedDerivEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnMarginEngine

@[expose] public section

/-!
# Linnik–Turán All-Conductor Deuring–Heilbronn Engine (`GRH32`, Part 3b)

Combines `turan_second_main_theorem_scaled` (`10*e`), `dirichlet_peeled_near_and_error`,
`dirichlet_coupled_iteratedDeriv_nonneg`, `zeta_neg_logDeriv_peeled_iteratedDeriv_bound`,
and `turan_lhs_exp_lower_bound` into the unconditional all-conductor Linnik–Turán
Deuring–Heilbronn theorem `linnik_turan_repulsion_from_f1_clean`.
-/

private lemma turan_sum_split_union (Z₂ Z₁₂ Z : Finset ℂ) (hZ : Z = Z₂ ∪ Z₁₂)
    (m₂ m₁₂ : ℂ → ℕ) (term : ℂ → ℂ) (e : Z ≃ Fin Z.card) :
    (∑ j : Fin Z.card,
        (((if ((e.symm j : ℂ) ∈ Z₂) then m₂ (e.symm j : ℂ) else 0) +
          (if ((e.symm j : ℂ) ∈ Z₁₂) then m₁₂ (e.symm j : ℂ) else 0) : ℕ) : ℂ) *
          term (e.symm j : ℂ)) =
      (∑ ρ ∈ Z₂, (m₂ ρ : ℂ) * term ρ) + (∑ ρ ∈ Z₁₂, (m₁₂ ρ : ℂ) * term ρ) := by
  subst hZ
  let Z' : Finset ℂ := Z₂ ∪ Z₁₂
  let f₂ : ℂ → ℂ := fun ρ => if ρ ∈ Z₂ then (m₂ ρ : ℂ) else 0
  let f₁₂ : ℂ → ℂ := fun ρ => if ρ ∈ Z₁₂ then (m₁₂ ρ : ℂ) else 0
  have h1 : (∑ j : Fin Z'.card,
        (((if ((e.symm j : ℂ) ∈ Z₂) then m₂ (e.symm j : ℂ) else 0) +
          (if ((e.symm j : ℂ) ∈ Z₁₂) then m₁₂ (e.symm j : ℂ) else 0) : ℕ) : ℂ) *
          term (e.symm j : ℂ)) =
      ∑ x : Z', (f₂ (x : ℂ) + f₁₂ (x : ℂ)) * term (x : ℂ) := by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (Equiv.sum_comp e.symm (fun x : Z' => (f₂ (x : ℂ) + f₁₂ (x : ℂ)) * term (x : ℂ)))
    dsimp only [f₂, f₁₂]
    push_cast
    rfl
  rw [h1, Finset.sum_coe_sort Z' (fun ρ => (f₂ ρ + f₁₂ ρ) * term ρ)]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset (Finset.subset_union_left : Z₂ ⊆ Z')
      (fun ρ _ hnot => by dsimp only [f₂]; simp only [hnot, ↓reduceIte, zero_mul])]
    exact Finset.sum_congr rfl fun ρ hρ => by dsimp only [f₂]; simp only [hρ, ↓reduceIte]
  · rw [← Finset.sum_subset (Finset.subset_union_right : Z₁₂ ⊆ Z')
      (fun ρ _ hnot => by dsimp only [f₁₂]; simp only [hnot, ↓reduceIte, zero_mul])]
    exact Finset.sum_congr rfl fun ρ hρ => by dsimp only [f₁₂]; simp only [hρ, ↓reduceIte]

private lemma linear_deuring_heilbronn_margin_step
    {Aζ_re A1_re rot_re S_norm x_pow err0 err lhs_tur mM_real ε : ℝ}
    (hcomb : 0 ≤ Aζ_re + A1_re + rot_re)
    (hAζ : Aζ_re ≤ 1 + 8 * err0)
    (hA1 : A1_re ≤ -x_pow + err)
    (hrot : rot_re ≤ -S_norm + 2 * err)
    (h1mx : 1 - x_pow ≤ 200 * mM_real * ε)
    (htur : lhs_tur ≤ S_norm)
    (hmarg : 3 * err + 8 * err0 ≤ 1 / 2 * lhs_tur) :
    1 / 2 * lhs_tur ≤ 200 * mM_real * ε := by
  linarith only [hcomb, hAζ, hA1, hrot, h1mx, htur, hmarg]

private lemma coupled_coeff_re_nonneg (δ : ℝ) (k : ℕ) (θ : ℝ) (cζ c₁ c₂ c₁₂ : ℂ)
    (hnonneg : 0 ≤ δ ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
      (cζ + c₁ + Complex.exp (-Complex.I * (θ : ℂ)) * (c₂ + c₁₂))).re) :
    0 ≤ ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * cζ)).re +
      ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * c₁)).re +
      (Complex.exp (-Complex.I * (θ : ℂ)) *
        ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * c₂) +
         (δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * c₁₂))).re := by
  have hmul : ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
      (cζ + c₁ + Complex.exp (-Complex.I * (θ : ℂ)) * (c₂ + c₁₂)))) =
      ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * cζ)) +
      ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * c₁)) +
      Complex.exp (-Complex.I * (θ : ℂ)) *
        (((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * c₂)) +
         ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * c₁₂))) := by
    ring
  have hre : 0 ≤ ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
      (cζ + c₁ + Complex.exp (-Complex.I * (θ : ℂ)) * (c₂ + c₁₂)))).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]; exact hnonneg
  rw [hmul, Complex.add_re, Complex.add_re] at hre
  exact hre

private lemma norm_exp_rot_add_le (θ : ℝ) (A₂ A₁₂ X₂ X₁₂ S : ℂ) (B : ℝ)
    (hS : S = X₂ + X₁₂) (hE2 : ‖A₂ + X₂‖ ≤ B) (hE12 : ‖A₁₂ + X₁₂‖ ≤ B)
    (hrot : (Complex.exp (-Complex.I * (θ : ℂ)) * S).re = ‖S‖) :
    (Complex.exp (-Complex.I * (θ : ℂ)) * (A₂ + A₁₂)).re ≤ -‖S‖ + 2 * B := by
  have hdecomp : Complex.exp (-Complex.I * (θ : ℂ)) * (A₂ + A₁₂) =
      Complex.exp (-Complex.I * (θ : ℂ)) * ((A₂ + X₂) + (A₁₂ + X₁₂)) -
        Complex.exp (-Complex.I * (θ : ℂ)) * S := by
    rw [hS]; ring
  rw [hdecomp, Complex.sub_re, hrot]
  have hnorm_e : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hre : (Complex.exp (-Complex.I * (θ : ℂ)) * ((A₂ + X₂) + (A₁₂ + X₁₂))).re ≤ 2 * B := by
    calc (Complex.exp (-Complex.I * (θ : ℂ)) * ((A₂ + X₂) + (A₁₂ + X₁₂))).re
        ≤ ‖Complex.exp (-Complex.I * (θ : ℂ)) * ((A₂ + X₂) + (A₁₂ + X₁₂))‖ := Complex.re_le_norm _
      _ = 1 * ‖(A₂ + X₂) + (A₁₂ + X₁₂)‖ := by rw [norm_mul, hnorm_e]
      _ ≤ ‖A₂ + X₂‖ + ‖A₁₂ + X₁₂‖ := by rw [one_mul]; exact norm_add_le _ _
      _ ≤ 2 * B := by linarith only [hE2, hE12]
  linarith only [hre]

private lemma zeta_a_zeta_bound {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 400) (k : ℕ) :
    ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
      iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) ((1 + δ : ℝ) : ℂ))).re ≤
      1 + 8 * (1 / 9 : ℝ) ^ k := by
  set s₁ : ℂ := ((1 + δ : ℝ) : ℂ)
  set A_ζ : ℂ := (δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
    iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) s₁)
  have hζ := zeta_neg_logDeriv_peeled_iteratedDeriv_bound hδ_pos (by linarith only [hδ_le] : δ ≤ 1 / 30) k
  have hmul_ζ : ‖A_ζ - 1‖ ≤ 8 * (k + 1 : ℝ) * (18 * δ) ^ (k + 1) := by
    have h1 : A_ζ - 1 = (δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
        iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) s₁ -
        (((δ ^ (k + 1) : ℝ) : ℂ)⁻¹)) := by
      dsimp only [A_ζ]
      rw [mul_sub, Complex.ofReal_pow,
        mul_inv_cancel₀ (pow_ne_zero (k + 1) (Complex.ofReal_ne_zero.mpr hδ_pos.ne'))]
    rw [h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    calc δ ^ (k + 1) * ‖((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * _ - _‖
        ≤ δ ^ (k + 1) * ((k + 1 : ℝ) * 8 * 18 ^ (k + 1)) := by gcongr
      _ = 8 * (k + 1 : ℝ) * (18 * δ) ^ (k + 1) := by rw [mul_pow]; ring
  have hk_18 : (k + 1 : ℝ) * (18 * δ) ^ (k + 1) ≤ (1 / 9 : ℝ) ^ k := by
    have h18_le : 18 * δ ≤ 1 / 20 := by linarith only [hδ_le]
    have hk_2pow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      have h : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
        induction n with
        | zero => norm_num
        | succ m ih => calc m + 1 + 1 ≤ 2 * (m + 1) := by linarith
          _ ≤ 2 * 2 ^ m := by gcongr
          _ = 2 ^ (m + 1) := by rw [pow_succ']
      exact_mod_cast h k
    calc (k + 1 : ℝ) * (18 * δ) ^ (k + 1)
        ≤ ((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ (k + 1) := by
          rw [show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]; gcongr
      _ = (1 / 20 : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ k) := by rw [pow_succ']; ring
      _ ≤ 1 * ((2 : ℝ) ^ k * (1 / 20 : ℝ) ^ k) := by gcongr; norm_num
      _ = (1 / 10 : ℝ) ^ k := by rw [one_mul, ← mul_pow]; norm_num
      _ ≤ (1 / 9 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hre1 : A_ζ.re - 1 ≤ 8 * (1 / 9 : ℝ) ^ k := by
    have h := (Complex.re_le_norm (A_ζ - 1)).trans hmul_ζ
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith only [h, hk_18]
  linarith only [hre1]

private lemma turan_to_epsilon_margin {M m k P₂ : ℕ} (hM1 : 1 ≤ M) (hP2_pos : 1 ≤ P₂)
    (hk_hi : k + 1 ≤ m + M) (hm_le_k : m ≤ k) (hm_def : m = max 15 (6 * M) + 8 * P₂)
    {δ L ε lam β₁ ρ₂_re Aζ_re A1_re rot_re S_norm : ℝ}
    (hδ_pos : 0 < δ) (hL_pos : 0 < L) (hε_pos : 0 < ε) (hlam_pos : 0 < lam) (hβ₁_lt : β₁ < 1)
    (hδL_lo : 1 / 200 < δ * L) (hδL_le_2P2 : δ * L ≤ (2 : ℝ) ^ P₂)
    (hM_ub : (M : ℝ) ≤ 1634 + 5920 * lam) (hP2_ub : (P₂ : ℝ) ≤ 8 + 8 * lam)
    (hε_def : ε = (1 - β₁) * L) (hlam_def : lam = (1 - ρ₂_re) * L)
    (hcomb : 0 ≤ Aζ_re + A1_re + rot_re)
    (hAζ : Aζ_re ≤ 1 + 8 * (1 / 9 : ℝ) ^ k)
    (hA1 : A1_re ≤ -((δ / (δ + (1 - β₁))) ^ (k + 1)) + (17000 * (δ * L) + 100) * (1 / 9 : ℝ) ^ k)
    (hrot : rot_re ≤ -S_norm + 2 * ((17000 * (δ * L) + 100) * (1 / 9 : ℝ) ^ k))
    (htur : ((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M * (4 / 5 : ℝ) ^ (m + M) ≤ S_norm) :
    (1 / 75000 : ℝ) / L * Real.log (Real.exp (-20000) / ε) ≤ 1 - ρ₂_re := by
  have hb1_pos : 0 < 1 - β₁ := sub_pos.mpr hβ₁_lt
  have hden : 0 < δ + (1 - β₁) := add_pos hδ_pos hb1_pos
  have hx0 : 0 ≤ δ / (δ + (1 - β₁)) := div_nonneg hδ_pos.le hden.le
  have hx1 : δ / (δ + (1 - β₁)) ≤ 1 := (div_le_one hden).mpr (by linarith only [hb1_pos])
  have hpow_le := real_one_sub_pow_le hx0 hx1 (k + 1)
  have h1mx : 1 - δ / (δ + (1 - β₁)) ≤ (1 - β₁) / δ := by
    calc 1 - δ / (δ + (1 - β₁)) = (1 - β₁) / (δ + (1 - β₁)) := by field_simp [hden.ne']; ring
      _ ≤ (1 - β₁) / δ := div_le_div_of_nonneg_left hb1_pos.le hδ_pos (by linarith only [hb1_pos])
  have hk_le_mM : ((k + 1 : ℕ) : ℝ) ≤ ((m + M : ℕ) : ℝ) := by exact_mod_cast hk_hi
  have h1mb1_le_200 : (1 - β₁) / δ ≤ 200 * ε := by
    rw [div_le_iff₀ hδ_pos]
    calc 1 - β₁ = ε / L := by rw [hε_def]; field_simp [hL_pos.ne']
      _ = ε * 1 / L := by ring
      _ ≤ ε * (200 * (δ * L)) / L := by gcongr; linarith only [hδL_lo]
      _ = 200 * ε * δ := by field_simp [hL_pos.ne']
  have h1mx_nn : 0 ≤ 1 - δ / (δ + (1 - β₁)) := sub_nonneg.mpr hx1
  have h1m_x : 1 - (δ / (δ + (1 - β₁))) ^ (k + 1) ≤ 200 * ((m + M : ℕ) : ℝ) * ε := calc
    1 - (δ / (δ + (1 - β₁))) ^ (k + 1)
        ≤ ((k + 1 : ℕ) : ℝ) * (1 - δ / (δ + (1 - β₁))) := hpow_le
    _ ≤ ((m + M : ℕ) : ℝ) * (200 * ε) :=
          mul_le_mul hk_le_mM (h1mx.trans h1mb1_le_200) h1mx_nn (Nat.cast_nonneg _)
    _ = 200 * ((m + M : ℕ) : ℝ) * ε := by ring
  obtain ⟨htur_margin, htur_exp⟩ :=
    hm_def ▸ turan_lhs_exp_lower_bound hM1 hP2_pos hlam_pos hM_ub hP2_ub
  have h19_mk : (1 / 9 : ℝ) ^ k ≤ (1 / 9 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le_k
  have herr_sum : 3 * ((17000 * (δ * L) + 100) * (1 / 9 : ℝ) ^ k) + 8 * (1 / 9 : ℝ) ^ k ≤
      (61000 : ℝ) * (2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ m := by
    have h2P2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ P₂ := one_le_pow₀ (by norm_num)
    have hcoeff : 51000 * (δ * L) + 308 ≤ 61000 * (2 : ℝ) ^ P₂ := by
      linarith only [hδL_le_2P2, h2P2_ge1]
    calc 3 * ((17000 * (δ * L) + 100) * (1 / 9 : ℝ) ^ k) + 8 * (1 / 9 : ℝ) ^ k
        = (51000 * (δ * L) + 308) * (1 / 9 : ℝ) ^ k := by ring
      _ ≤ (61000 * (2 : ℝ) ^ P₂) * (1 / 9 : ℝ) ^ m :=
            mul_le_mul hcoeff h19_mk (pow_nonneg (by norm_num) _)
              (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have htur_eps := linear_deuring_heilbronn_margin_step hcomb hAζ hA1 hrot h1m_x htur
    (herr_sum.trans htur_margin)
  have hmM_pos : (0 : ℝ) < ((m + M : ℕ) : ℝ) := by exact_mod_cast (Nat.add_pos_right m hM1)
  have h1 := div_le_div_of_nonneg_right htur_eps (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) hmM_pos.le)
  have hrhs_eq : (200 * ((m + M : ℕ) : ℝ) * ε) / (200 * ((m + M : ℕ) : ℝ)) = ε := by
    field_simp [hmM_pos.ne']
  have hlhs_eq : ((1 / 2 : ℝ) * (((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M *
      (4 / 5 : ℝ) ^ (m + M))) / (200 * ((m + M : ℕ) : ℝ)) =
      (1 / 400 : ℝ) / ((m + M : ℕ) : ℝ) *
        (((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M * (4 / 5 : ℝ) ^ (m + M)) := by ring
  rw [hrhs_eq, hlhs_eq] at h1
  have hε_exp_lb : Real.exp (-20000 - 75000 * lam) ≤ ε := htur_exp.trans h1
  have hexp_ratio : Real.exp (-20000 : ℝ) / ε ≤ Real.exp (75000 * lam) := by
    rw [div_le_iff₀ hε_pos]
    calc Real.exp (-20000 : ℝ) = Real.exp (-20000 - 75000 * lam) * Real.exp (75000 * lam) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ ε * Real.exp (75000 * lam) := mul_le_mul_of_nonneg_right hε_exp_lb (Real.exp_pos _).le
      _ = Real.exp (75000 * lam) * ε := mul_comm _ _
  have hlog_le : Real.log (Real.exp (-20000 : ℝ) / ε) ≤ 75000 * lam :=
    (Real.log_le_log (div_pos (Real.exp_pos _) hε_pos) hexp_ratio).trans_eq (Real.log_exp _)
  rw [show (1 / 75000 : ℝ) / L * Real.log (Real.exp (-20000) / ε) =
      Real.log (Real.exp (-20000) / ε) / (75000 * L) by ring,
    div_le_iff₀ (mul_pos (by norm_num) hL_pos)]
  calc Real.log (Real.exp (-20000) / ε) ≤ 75000 * lam := hlog_le
    _ = (1 - ρ₂_re) * (75000 * L) := by rw [hlam_def]; ring

/-- **Unconditional Linnik–Turán Deuring–Heilbronn Repulsion (`F₁`-Clean Regime):**
    Given any real primitive `χ₁ mod N₁` (`N₁ ≥ 2`, `χ₁ ^ 2 = 1`) with real zero `β₁ < 1` and
    any distinct primitive `χ₂ mod N₂` (`N₂ ≥ 2`) with zero `ρ₂`, whenever non-`β₁` zeros of
    `L(·, χ₁)` stay outside `9 * δ` of `1 + δ` (`δ := max (min (1/400) (1/L)) (4*(1 - ρ₂.re))`),
    `turan_second_main_theorem_scaled` + `dirichlet_peeled_near_and_error` +
    `zeta_neg_logDeriv_peeled_iteratedDeriv_bound` unconditionally repel `ρ₂` away from `1`
    proportionally to `Real.log (Real.exp (-20000) / ((1 - β₁) * L))`. -/
public theorem linnik_turan_repulsion_from_f1_clean {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1) (hρ₂_zero : DirichletCharacter.LFunction χ₂ ρ₂ = 0)
    (h_f1_clean :
      let L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|ρ₂.im| + 3))
      let δ : ℝ := max (min (1 / 400) (1 / L)) (4 * (1 - ρ₂.re))
      1 - ρ₂.re < 1 / 1600 →
      ∀ ρ₁ : ℂ, ρ₁ ∈ Metric.closedBall ((1 + δ : ℝ) : ℂ) (5 / 12 : ℝ) →
        DirichletCharacter.LFunction χ₁ ρ₁ = 0 → ρ₁ ≠ (β₁ : ℂ) →
          9 * δ ≤ ‖((1 + δ : ℝ) : ℂ) - ρ₁‖) :
    let L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|ρ₂.im| + 3))
    min (1 / 1600 : ℝ) ((1 / 75000 : ℝ) / L * Real.log (Real.exp (-20000) / ((1 - β₁) * L))) ≤
      1 - ρ₂.re := by
  intro L
  by_cases h_sat : 1 / 1600 ≤ 1 - ρ₂.re
  · exact (min_le_left _ _).trans h_sat
  push Not at h_sat
  have hN₁R : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN₂R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have h12_prod : (12 : ℝ) ≤ (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) := by
    have h4 : (4 : ℝ) ≤ (N₁ * N₂ : ℝ) := by nlinarith
    have h3 : (3 : ℝ) ≤ |ρ₂.im| + 3 := by linarith [abs_nonneg ρ₂.im]
    nlinarith
  have hL_gt : (12 / 5 : ℝ) < L :=
    lt_of_lt_of_le twelve_fifths_lt_log_twelve (Real.log_le_log (by norm_num) h12_prod)
  have hL_pos : 0 < L := by linarith
  set ε : ℝ := (1 - β₁) * L
  have hε_pos : 0 < ε := mul_pos (sub_pos.mpr hβ₁_lt) hL_pos
  by_cases hε_ge : Real.exp (-20000) ≤ ε
  · have hlog_le0 : Real.log (Real.exp (-20000) / ε) ≤ 0 :=
      Real.log_nonpos (div_nonneg (Real.exp_pos _).le hε_pos.le) ((div_le_one hε_pos).mpr hε_ge)
    have hneg : (1 / 75000 : ℝ) / L * Real.log (Real.exp (-20000) / ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_le0
    exact (min_le_right _ _).trans (hneg.trans (sub_pos.mpr hρ₂_re).le)
  push Not at hε_ge
  set δ : ℝ := max (min (1 / 400) (1 / L)) (4 * (1 - ρ₂.re))
  have hδ_pos : 0 < δ := lt_of_lt_of_le (lt_min (by norm_num) (one_div_pos.mpr hL_pos)) (le_max_left _ _)
  have hδ_le : δ ≤ 1 / 400 := max_le (min_le_left _ _) (by linarith)
  have h4ρ_le : 4 * (1 - ρ₂.re) ≤ δ := le_max_right _ _
  set lam : ℝ := (1 - ρ₂.re) * L
  have hlam_pos : 0 < lam := mul_pos (sub_pos.mpr hρ₂_re) hL_pos
  have hδL_lo : (1 / 200 : ℝ) < δ * L := by
    rcases le_or_gt (1 / 400 : ℝ) (1 / L) with h400 | hL400
    · have h1 : (1 / 400 : ℝ) ≤ δ := (min_eq_left h400) ▸ le_max_left _ _
      nlinarith
    · have h1 : 1 / L ≤ δ := (min_eq_right hL400.le) ▸ le_max_left _ _
      calc (1 / 200 : ℝ) < 1 := by norm_num
        _ = (1 / L) * L := (one_div_mul_cancel hL_pos.ne').symm
        _ ≤ δ * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
  have hδL_ub : δ * L ≤ 1 + 4 * lam := by
    have hδ_le_max : δ ≤ max (1 / L) (4 * (1 - ρ₂.re)) :=
      max_le (le_max_of_le_left (min_le_right _ _)) (le_max_right _ _)
    have hmax_le_add : max (1 / L) (4 * (1 - ρ₂.re)) ≤ 1 / L + 4 * (1 - ρ₂.re) :=
      max_le (by linarith [sub_pos.mpr hρ₂_re]) (by linarith [one_div_pos.mpr hL_pos])
    calc δ * L ≤ (1 / L + 4 * (1 - ρ₂.re)) * L := mul_le_mul_of_nonneg_right (hδ_le_max.trans hmax_le_add) hL_pos.le
      _ = 1 + 4 * lam := by rw [add_mul, one_div_mul_cancel hL_pos.ne']; dsimp only [lam]; ring
  set N₁₂ : ℕ := Nat.lcm N₁ N₂
  have hN₁₂_pos : 0 < N₁₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (NeZero.ne N₁) (NeZero.ne N₂))
  have hNe₁₂ : NeZero N₁₂ := ⟨hN₁₂_pos.ne'⟩
  have hN₁₂_ge2 : 2 ≤ N₁₂ := hN₁.trans (Nat.le_of_dvd hN₁₂_pos (Nat.dvd_lcm_left N₁ N₂))
  have hN₁₂_le : N₁₂ ≤ N₁ * N₂ := Nat.le_of_dvd (mul_pos (NeZero.pos N₁) (NeZero.pos N₂))
    (Nat.lcm_dvd (Nat.dvd_mul_right N₁ N₂) (Nat.dvd_mul_left N₂ N₁))
  set ψ : DirichletCharacter ℂ N₁₂ := DirichletCharacter.mul χ₁ χ₂
  have hχ₁_ne1 : χ₁ ≠ 1 := ne_one_of_isPrimitive_two_le hN₁ h₁p
  have hχ₂_ne1 : χ₂ ≠ 1 := ne_one_of_isPrimitive_two_le hN₂ h₂p
  have hψ_ne1 : ψ ≠ 1 := mul_ne_one_of_real_primitive_and_distinct_primitive h₁p h₂p h₁2 hdist
  have hL₁_le : Real.log ((N₁ : ℝ) * (|0| + 3)) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    have h0 : |0| + (3 : ℝ) = 3 := by simp
    rw [h0]
    calc (N₁ : ℝ) * 3 ≤ (N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg ρ₂.im]) (by linarith)
      _ = (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) := by ring
  have hL₂_le : Real.log ((N₂ : ℝ) * (|ρ₂.im| + 3)) ≤ L :=
    Real.log_le_log (by positivity) (by nlinarith [abs_nonneg ρ₂.im])
  have hL₁₂_le : Real.log ((N₁₂ : ℝ) * (|ρ₂.im| + 3)) ≤ L :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hN₁₂_le) (by linarith [abs_nonneg ρ₂.im]))
  obtain ⟨Z₁_near, hZ₁_props, hZ₁_mem, _, hZ₁_err⟩ :=
    dirichlet_peeled_near_and_error hN₁ hχ₁_ne1 hδ_pos hδ_le 0 hL₁_le
  obtain ⟨Z₂_near, hZ₂_props, hZ₂_mem, hZ₂_cnt, hZ₂_err⟩ :=
    dirichlet_peeled_near_and_error hN₂ hχ₂_ne1 hδ_pos hδ_le ρ₂.im hL₂_le
  obtain ⟨Z₁₂_near, hZ₁₂_props, _, hZ₁₂_cnt, hZ₁₂_err⟩ :=
    @dirichlet_peeled_near_and_error N₁₂ hNe₁₂ hN₁₂_ge2 ψ hψ_ne1 δ L hδ_pos hδ_le ρ₂.im hL₁₂_le
  set s₁ : ℂ := ((1 + δ : ℝ) : ℂ)
  set s₂ : ℂ := ((1 + δ : ℝ) : ℂ) + Complex.I * (ρ₂.im : ℂ)
  have hs₁_eq : s₁ + Complex.I * (0 : ℝ) = s₁ := by simp
  have he_lt_1000 : Real.exp (-20000 : ℝ) < 1 / 1000 := by
    have h2_10 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      calc (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
        _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
    calc Real.exp (-20000 : ℝ) ≤ Real.exp (-10 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
      _ ≤ ((2 : ℝ) ^ 10)⁻¹ := inv_anti₀ (by positivity) h2_10
      _ < 1 / 1000 := by norm_num
  have hε_lt_1000 : ε < 1 / 1000 := hε_ge.trans he_lt_1000
  have h1mb1_lt_8δ : 1 - β₁ < 8 * δ := by
    have h1 : (1 - β₁) * L < 1 / 1000 := hε_lt_1000
    have h2 : (1 / 1000 : ℝ) < 8 * (1 / 200 : ℝ) := by norm_num
    nlinarith [hδL_lo]
  have hs1_b1 : ‖s₁ - (β₁ : ℂ)‖ = δ + (1 - β₁) := by
    rw [show s₁ - (β₁ : ℂ) = ((δ + (1 - β₁) : ℝ) : ℂ) by dsimp only [s₁]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [sub_pos.mpr hβ₁_lt])]
  have hβ₁_mem : (β₁ : ℂ) ∈ Z₁_near := by
    refine hZ₁_mem (β₁ : ℂ) ?_ hβ₁_zero ?_
    · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      simpa [hs₁_eq, hs1_b1] using (by linarith : δ + (1 - β₁) ≤ 5 / 12)
    · rw [hs₁_eq, hs1_b1]; linarith
  have hZ₁_eq_sing : Z₁_near = {(β₁ : ℂ)} := by
    ext ρ
    simp only [Finset.mem_singleton]
    constructor
    · intro hρ
      obtain ⟨_, hρ0, _, hρ_lt⟩ := hZ₁_props ρ hρ
      rw [hs₁_eq] at hρ_lt
      by_contra hne
      have hρ_cb' : ρ ∈ Metric.closedBall ((1 + δ : ℝ) : ℂ) (5 / 12 : ℝ) := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hρ_lt.le.trans (by linarith)
      exact not_le.mpr hρ_lt (h_f1_clean h_sat ρ hρ_cb' hρ0 hne)
    · rintro rfl; exact hβ₁_mem
  have hs2_ρ2 : s₂ - ρ₂ = ((δ + (1 - ρ₂.re) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [s₂, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    · simp only [s₂, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
        sub_self]
  have hs2_ρ2_norm : ‖s₂ - ρ₂‖ = δ + (1 - ρ₂.re) := by
    rw [hs2_ρ2, Complex.norm_real, Real.norm_of_nonneg (by linarith [sub_pos.mpr hρ₂_re])]
  have hρ₂_mem : ρ₂ ∈ Z₂_near := by
    refine hZ₂_mem ρ₂ ?_ hρ₂_zero (by rw [hs2_ρ2_norm]; linarith)
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    simpa [hs2_ρ2_norm] using (by linarith : δ + (1 - ρ₂.re) ≤ 5 / 12)
  set Z_near : Finset ℂ := Z₂_near ∪ Z₁₂_near
  set M : ℕ := Z_near.card
  have hM1 : 1 ≤ M := Finset.card_pos.mpr ⟨ρ₂, Finset.mem_union_left _ hρ₂_mem⟩
  have hM_ub : (M : ℝ) ≤ 1634 + 5920 * lam := by
    have hZ2_card : (Z₂_near.card : ℝ) ≤ 740 * (δ * L) + 77 := by
      have hsum : (Z₂_near.card : ℝ) ≤
          ∑ ρ ∈ Z₂_near, ((analyticOrderAt (DirichletCharacter.LFunction χ₂) ρ).toNat : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast (hZ₂_props ρ hρ).2.2.1
      exact hsum.trans hZ₂_cnt
    have hZ12_card : (Z₁₂_near.card : ℝ) ≤ 740 * (δ * L) + 77 := by
      have hsum : (Z₁₂_near.card : ℝ) ≤
          ∑ ρ ∈ Z₁₂_near, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast (hZ₁₂_props ρ hρ).2.2.1
      exact hsum.trans hZ₁₂_cnt
    have hM_le_sum : (M : ℝ) ≤ (Z₂_near.card : ℝ) + (Z₁₂_near.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Z₂_near Z₁₂_near
    nlinarith
  set P₂ : ℕ := Nat.clog 2 (Nat.ceil (δ * L) + 2)
  have hP2_pos : 1 ≤ P₂ := by
    have h3 : 2 ^ 0 < Nat.ceil (δ * L) + 2 := by
      have h1 : 1 ≤ Nat.ceil (δ * L) := Nat.ceil_pos.mpr (by positivity)
      linarith
    exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr h3
  have hδL_le_2P2 : δ * L ≤ (2 : ℝ) ^ P₂ := by
    have hle : Nat.ceil (δ * L) + 2 ≤ 2 ^ P₂ := Nat.le_pow_clog (by norm_num) _
    have h1 : δ * L ≤ (Nat.ceil (δ * L) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (δ * L) : ℝ) ≤ ((2 ^ P₂ : ℕ) : ℝ) := by
      exact_mod_cast (by linarith : Nat.ceil (δ * L) ≤ 2 ^ P₂)
    exact_mod_cast (by simpa using h1.trans h2)
  have hP2_ub : (P₂ : ℝ) ≤ 8 + 8 * lam := by
    have hpow_lt : 2 ^ (P₂ - 1) < Nat.ceil (δ * L) + 2 := by
      by_contra hle; push Not at hle
      have hclog := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      exact absurd hclog (not_le.mpr (Nat.sub_lt hP2_pos zero_lt_one))
    have hk_le_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
      induction n with
      | zero => norm_num
      | succ m ih => calc m + 1 + 1 ≤ 2 * (m + 1) := by linarith
        _ ≤ 2 * 2 ^ m := by gcongr
        _ = 2 ^ (m + 1) := by rw [pow_succ']
    have hP2_lt_2 : P₂ ≤ 2 ^ (P₂ - 1) := by
      have := hk_le_pow (P₂ - 1)
      rwa [Nat.sub_add_cancel hP2_pos] at this
    have hceil_lt : (Nat.ceil (δ * L) : ℝ) < δ * L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hP2R_lt : (P₂ : ℝ) < δ * L + 3 := by
      have h1 : (P₂ : ℝ) < ((Nat.ceil (δ * L) + 2 : ℕ) : ℝ) := by
        exact_mod_cast lt_of_le_of_lt hP2_lt_2 hpow_lt
      push_cast at h1; linarith
    linarith
  set e : Z_near ≃ Fin M := Z_near.equivFin
  set ρ_of : Fin M → ℂ := fun j => (e.symm j : ℂ)
  set j_target : Fin M := e ⟨ρ₂, Finset.mem_union_left _ hρ₂_mem⟩
  have hρ_target : ρ_of j_target = ρ₂ := by dsimp only [ρ_of, j_target]; simp
  set m₂_fn : ℂ → ℕ := fun ρ =>
    if ρ ∈ Z₂_near then (analyticOrderAt (DirichletCharacter.LFunction χ₂) ρ).toNat else 0
  set m₁₂_fn : ℂ → ℕ := fun ρ =>
    if ρ ∈ Z₁₂_near then (analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat else 0
  set z_fn : Fin M → ℂ := fun j => (δ : ℂ) / (s₂ - ρ_of j)
  set b_fn : Fin M → ℝ := fun j => ((m₂_fn (ρ_of j) + m₁₂_fn (ρ_of j) : ℕ) : ℝ)
  have hb_ge1 : ∀ j : Fin M, 1 ≤ b_fn j := fun j => by
    dsimp only [b_fn, m₂_fn, m₁₂_fn, ρ_of]
    rcases Finset.mem_union.mp (e.symm j).2 with h2 | h12
    · have h1 := (hZ₂_props (e.symm j : ℂ) h2).2.2.1
      simp only [h2, ↓reduceIte]
      exact_mod_cast Nat.le_add_right_of_le h1
    · have h1 := (hZ₁₂_props (e.symm j : ℂ) h12).2.2.1
      simp only [h12, ↓reduceIte]
      exact_mod_cast Nat.le_add_left_of_le h1
  have hz_le1 : ∀ j : Fin M, ‖z_fn j‖ ≤ 1 := fun j => by
    dsimp only [z_fn]
    have hρ_re_lt1 : (ρ_of j).re < 1 := by
      rcases Finset.mem_union.mp (e.symm j).2 with h2 | h12
      · by_contra hge; push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₂ (Or.inl hχ₂_ne1) hge (hZ₂_props _ h2).2.1
      · by_contra hge; push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ_ne1) hge (hZ₁₂_props _ h12).2.1
    have hre_gt_δ : δ < (s₂ - ρ_of j).re := by
      simp only [s₂, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
      linarith
    have hnorm_pos : 0 < ‖s₂ - ρ_of j‖ :=
      lt_of_lt_of_le hδ_pos (hre_gt_δ.le.trans (Complex.re_le_norm _))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, div_le_one hnorm_pos]
    exact hre_gt_δ.le.trans (Complex.re_le_norm _)
  have hz_t_ne0 : z_fn j_target ≠ 0 := by
    dsimp only [z_fn]; rw [hρ_target, hs2_ρ2]
    exact div_ne_zero (by exact_mod_cast hδ_pos.ne')
      (by exact_mod_cast (by linarith [sub_pos.mpr hρ₂_re] : δ + (1 - ρ₂.re) ≠ 0))
  set m : ℕ := max 15 (6 * M) + 8 * P₂
  obtain ⟨ν, hν_mem, htur⟩ := turan_second_main_theorem_scaled hM1 m j_target hz_t_ne0 hz_le1 hb_ge1
  have hν_lo : m + 1 ≤ ν := (Finset.mem_Icc.mp hν_mem).1
  have hν_hi : ν ≤ m + M := (Finset.mem_Icc.mp hν_mem).2
  set k : ℕ := ν - 1
  have hk_succ : k + 1 = ν := Nat.sub_add_cancel (by linarith)
  have hm_le_k : m ≤ k := by linarith
  have hk15 : 15 ≤ k := le_trans (le_add_of_le_left (le_max_left 15 (6 * M))) hm_le_k
  have hzt_ge : (4 / 5 : ℝ) ≤ ‖z_fn j_target‖ := by
    dsimp only [z_fn]; rw [hρ_target, hs2_ρ2, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hδ_pos.le, Real.norm_of_nonneg (by linarith [sub_pos.mpr hρ₂_re])]
    rw [le_div_iff₀ (by linarith [sub_pos.mpr hρ₂_re])]; linarith
  have htur_sub : ((M : ℝ) / (10 * Real.exp 1 * ((m : ℝ) + (M : ℝ)))) ^ M * (4 / 5 : ℝ) ^ (m + M) ≤
      ‖∑ j : Fin M, (b_fn j : ℂ) * z_fn j ^ (k + 1)‖ := by
    have hpow_ge : (4 / 5 : ℝ) ^ (m + M) ≤ ‖z_fn j_target‖ ^ (m + M) :=
      pow_le_pow_left₀ (by norm_num) hzt_ge _
    rw [← hk_succ] at htur
    have hbase_nn : 0 ≤ ((M : ℝ) / (10 * Real.exp 1 * ((m : ℝ) + (M : ℝ)))) ^ M :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le)
          (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) _
    exact (mul_le_mul_of_nonneg_left hpow_ge hbase_nn).trans htur
  set S_near_ν : ℂ := ∑ j : Fin M, (b_fn j : ℂ) * z_fn j ^ (k + 1)
  have hmM_cast : ((m + M : ℕ) : ℝ) = (m : ℝ) + (M : ℝ) := Nat.cast_add m M
  have htur' : ((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M * (4 / 5 : ℝ) ^ (m + M) ≤
      ‖S_near_ν‖ := by
    rw [hmM_cast]
    exact htur_sub
  have hS_split : S_near_ν =
      (∑ ρ ∈ Z₂_near, ((analyticOrderAt (DirichletCharacter.LFunction χ₂) ρ).toNat : ℂ) *
        ((δ : ℂ) / (s₂ - ρ)) ^ (k + 1)) +
      (∑ ρ ∈ Z₁₂_near, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
        ((δ : ℂ) / (s₂ - ρ)) ^ (k + 1)) :=
    turan_sum_split_union Z₂_near Z₁₂_near Z_near rfl
      (fun ρ => (analyticOrderAt (DirichletCharacter.LFunction χ₂) ρ).toNat)
      (fun ρ => (analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat)
      (fun ρ => ((δ : ℂ) / (s₂ - ρ)) ^ (k + 1)) e
  set θ : ℝ := Complex.arg S_near_ν
  have hrot_S : (Complex.exp (-Complex.I * (θ : ℂ)) * S_near_ν).re = ‖S_near_ν‖ := by
    have hmul_arg : Complex.exp (-Complex.I * (θ : ℂ)) * S_near_ν = (‖S_near_ν‖ : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I S_near_ν
      calc Complex.exp (-Complex.I * (θ : ℂ)) * S_near_ν
          = Complex.exp (-Complex.I * (θ : ℂ)) * ((‖S_near_ν‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              nth_rw 1 [← h]
        _ = (‖S_near_ν‖ : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
        _ = (‖S_near_ν‖ : ℂ) * Complex.exp ((-Complex.I * (θ : ℂ)) + (θ : ℂ) * Complex.I) := by rw [← Complex.exp_add]
        _ = (‖S_near_ν‖ : ℂ) := by rw [show -Complex.I * (θ : ℂ) + (θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one]
    rw [hmul_arg, Complex.ofReal_re]
  have hnonneg := mul_nonneg (pow_nonneg hδ_pos.le (k + 1))
    (@dirichlet_coupled_iteratedDeriv_nonneg N₁ N₂ _ _ hNe₁₂ χ₁ χ₂ h₁2 (1 + δ) (by linarith) ρ₂.im θ k)
  set A_ζ : ℂ := (δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
    iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) s₁)
  set A_1 : ℂ := (δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
    iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₁) w /
      DirichletCharacter.LFunction χ₁ w) s₁)
  set A_2 : ℂ := (δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
    iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₂) w /
      DirichletCharacter.LFunction χ₂ w) s₂)
  set A_12 : ℂ := (δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
    iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
      DirichletCharacter.LFunction ψ w) s₂)
  have hcomb_re_nn : 0 ≤ A_ζ.re + A_1.re + (Complex.exp (-Complex.I * (θ : ℂ)) * (A_2 + A_12)).re := by
    have hnn := coupled_coeff_re_nonneg δ k θ
      (iteratedDeriv k (fun w => -deriv riemannZeta w / riemannZeta w) s₁)
      (iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₁) w /
        DirichletCharacter.LFunction χ₁ w) s₁)
      (iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₂) w /
        DirichletCharacter.LFunction χ₂ w) s₂)
      (iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
        DirichletCharacter.LFunction ψ w) s₂)
      hnonneg
    exact hnn
  have hAζ_ub : A_ζ.re ≤ 1 + 8 * (1 / 9 : ℝ) ^ k :=
    zeta_a_zeta_bound hδ_pos hδ_le k
  have hA1_ub : A_1.re ≤ -((δ / (δ + (1 - β₁))) ^ (k + 1)) +
      (17000 * (δ * L) + 100) * (1 / 9 : ℝ) ^ k := by
    have h1 := hZ₁_err k hk15
    rw [hs₁_eq, hZ₁_eq_sing, Finset.sum_singleton] at h1
    have hm1_ge : (1 : ℝ) ≤ ((analyticOrderAt (DirichletCharacter.LFunction χ₁) (β₁ : ℂ)).toNat : ℝ) := by
      exact_mod_cast (hZ₁_props (β₁ : ℂ) hβ₁_mem).2.2.1
    have h_diff_pos : 0 < δ + (1 - β₁) := add_pos hδ_pos (sub_pos.mpr hβ₁_lt)
    have h_sum_eq : (((analyticOrderAt (DirichletCharacter.LFunction χ₁) (β₁ : ℂ)).toNat : ℂ) *
        ((δ : ℂ) / (s₁ - (β₁ : ℂ))) ^ (k + 1)).re =
        ((analyticOrderAt (DirichletCharacter.LFunction χ₁) (β₁ : ℂ)).toNat : ℝ) *
          (δ / (δ + (1 - β₁))) ^ (k + 1) := by
      have hs1_b1' : s₁ - (β₁ : ℂ) = ((δ + (1 - β₁) : ℝ) : ℂ) := by dsimp only [s₁]; push_cast; ring
      rw [hs1_b1', ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre_le := (Complex.re_le_norm _).trans h1
    rw [Complex.add_re, h_sum_eq] at hre_le
    have h_m1_pow : (δ / (δ + (1 - β₁))) ^ (k + 1) ≤
        ((analyticOrderAt (DirichletCharacter.LFunction χ₁) (β₁ : ℂ)).toNat : ℝ) *
          (δ / (δ + (1 - β₁))) ^ (k + 1) :=
      le_mul_of_one_le_left (pow_nonneg (div_nonneg hδ_pos.le h_diff_pos.le) _) hm1_ge
    have hA1_eq : (↑δ ^ (k + 1) * ((-1 : ℂ) ^ k / ↑(Nat.factorial k) *
        iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction χ₁) w /
          DirichletCharacter.LFunction χ₁ w) s₁)).re = A_1.re := rfl
    rw [hA1_eq] at hre_le
    linarith only [hre_le, h_m1_pow]
  have hA2_ub : (Complex.exp (-Complex.I * (θ : ℂ)) * (A_2 + A_12)).re ≤
      -‖S_near_ν‖ + 2 * ((17000 * (δ * L) + 100) * (1 / 9 : ℝ) ^ k) :=
    norm_exp_rot_add_le θ A_2 A_12
      (∑ ρ ∈ Z₂_near, ((analyticOrderAt (DirichletCharacter.LFunction χ₂) ρ).toNat : ℂ) *
        ((δ : ℂ) / (s₂ - ρ)) ^ (k + 1))
      (∑ ρ ∈ Z₁₂_near, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
        ((δ : ℂ) / (s₂ - ρ)) ^ (k + 1))
      S_near_ν ((17000 * (δ * L) + 100) * (1 / 9 : ℝ) ^ k)
      hS_split (hZ₂_err k hk15) (hZ₁₂_err k hk15) hrot_S
  have hfin := turan_to_epsilon_margin hM1 hP2_pos (by rw [hk_succ]; exact hν_hi) hm_le_k rfl
    hδ_pos hL_pos hε_pos hlam_pos hβ₁_lt hδL_lo hδL_le_2P2 hM_ub hP2_ub rfl rfl
    hcomb_re_nn hAζ_ub hA1_ub hA2_ub htur'
  exact (min_le_right _ _).trans hfin

#print axioms linnik_turan_repulsion_from_f1_clean

end
end ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnLinnikTuranEngine
