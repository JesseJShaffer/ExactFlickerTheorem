module

public import RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
public import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ChebyshevMinimaxEngine

open Filter Set Topology

@[expose] public section

/-!
# Chebyshev Minimax Gap Engine (`GRH32`, Part 0)

Self-contained construction of the Chebyshev polynomials `chebPoly n` on `ℝ` and proof of the
minimax gap lower bound on `[R₀, 1]`: for any `M ≥ 1`, `R₀ < 1`, and `r : Fin M → ℝ`, there exists
`r₀ ∈ [R₀, 1]` with `2 * ((1 - R₀) / 4) ^ M ≤ ∏ j, |r₀ - r j|`.
-/

private noncomputable def chebPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.C 2 * Polynomial.X * chebPoly (n + 1) - chebPoly n

private lemma chebPoly_eval_cos (n : ℕ) (θ : ℝ) :
    (chebPoly n).eval (Real.cos θ) = Real.cos (n * θ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [chebPoly]
    · simp [chebPoly]
    · have ih1 := ih (k + 1) (by linarith)
      have ih0 := ih k (by linarith)
      simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, ih1, ih0]
      have hadd := Real.cos_add ((k + 1 : ℕ) * θ) θ
      have hsub := Real.cos_sub ((k + 1 : ℕ) * θ) θ
      have h1 : ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have h2 : ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ := by push_cast; ring
      rw [h1] at hadd; rw [h2] at hsub
      linarith

private lemma chebPoly_degree_and_leadingCoeff (n : ℕ) :
    (chebPoly n).natDegree = n ∧ (chebPoly n).leadingCoeff = (2 : ℝ) ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [chebPoly]
    · simp [chebPoly]
    · obtain ⟨hd1, hl1⟩ := ih (k + 1) (by linarith)
      obtain ⟨hd0, _⟩ := ih k (by linarith)
      have hne1 : chebPoly (k + 1) ≠ 0 := fun h0 => by
        rw [h0, Polynomial.leadingCoeff_zero] at hl1
        have hpos : (0 : ℝ) < 2 ^ (k + 1 - 1) := by positivity
        linarith
      have hdeg_lhs : (Polynomial.C (2 : ℝ) * Polynomial.X * chebPoly (k + 1)).natDegree = k + 2 := by
        rw [mul_assoc, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_mul hne1, hd1]
      have hlc_lhs : (Polynomial.C (2 : ℝ) * Polynomial.X * chebPoly (k + 1)).leadingCoeff =
          (2 : ℝ) ^ (k + 1) := by
        rw [mul_assoc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, hl1,
          Nat.add_sub_cancel, pow_succ']
      have hne_lhs : Polynomial.C (2 : ℝ) * Polynomial.X * chebPoly (k + 1) ≠ 0 := by
        intro h0; have := congrArg Polynomial.leadingCoeff h0
        rw [hlc_lhs, Polynomial.leadingCoeff_zero] at this
        have hpos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
        linarith
      have hdeg_lt : (chebPoly k).degree <
          (Polynomial.C (2 : ℝ) * Polynomial.X * chebPoly (k + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree hne_lhs, hdeg_lhs]
        exact Polynomial.degree_le_natDegree.trans_lt (by rw [hd0]; exact_mod_cast (by linarith : k < k + 2))
      refine ⟨?_, ?_⟩
      · dsimp only [chebPoly]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
          calc (chebPoly k).natDegree = k := hd0
            _ < k + 2 := by linarith
            _ = _ := hdeg_lhs.symm), hdeg_lhs]
      · dsimp only [chebPoly]
        rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt, hlc_lhs, Nat.add_sub_cancel]

private lemma chebyshev_linear_affine_natDegree {a b : ℝ} (ha : a ≠ 0) (M : ℕ) :
    ((chebPoly M).comp
        (Polynomial.C (1 / a) * (Polynomial.X - Polynomial.C b))).natDegree = M ∧
      ((chebPoly M).comp
        (Polynomial.C (1 / a) * (Polynomial.X - Polynomial.C b))).leadingCoeff =
        (2 : ℝ) ^ (M - 1) * (1 / a) ^ M := by
  set L : Polynomial ℝ := Polynomial.C (1 / a) * (Polynomial.X - Polynomial.C b)
  have hL_deg : L.natDegree = 1 := by
    dsimp only [L]
    rw [Polynomial.natDegree_C_mul (one_div_ne_zero ha), Polynomial.natDegree_X_sub_C]
  have hL_lc : L.leadingCoeff = 1 / a := by
    dsimp only [L]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_sub_C, mul_one]
  obtain ⟨hT_deg, hT_lc⟩ := chebPoly_degree_and_leadingCoeff M
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_comp, hT_deg, hL_deg, mul_one]
  · rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero), hT_deg, hT_lc, hL_lc]

/-- **Chebyshev Minimax Gap Lemma on `[R₀, 1]`:**
    For any `M ≥ 1`, `R₀ < 1`, and finite family `r : Fin M → ℝ`, there exists `r₀ ∈ [R₀, 1]`
    satisfying `2 * ((1 - R₀) / 4) ^ M ≤ ∏ j, |r₀ - r j|`. -/
public theorem chebyshev_minimax_gap_on_Icc {M : ℕ} (hM : 1 ≤ M) {R₀ : ℝ} (hR₀ : R₀ < 1)
    (r : Fin M → ℝ) :
    ∃ r₀ ∈ Set.Icc R₀ 1, 2 * ((1 - R₀) / 4) ^ M ≤ ∏ j : Fin M, |r₀ - r j| := by
  have hM_ne : M ≠ 0 := by linarith
  set a : ℝ := (1 - R₀) / 2
  set b : ℝ := (1 + R₀) / 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have ha_ne : a ≠ 0 := ha_pos.ne'
  set B : ℝ := 2 * ((1 - R₀) / 4) ^ M
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set P : Polynomial ℝ := ∏ j : Fin M, (Polynomial.X - Polynomial.C (r j))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (r j)
  have hP_deg : P.natDegree = M := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (r j))]
    simp
  have hP_eval : ∀ x : ℝ, P.eval x = ∏ j : Fin M, (x - r j) := fun x => by
    dsimp only [P]
    rw [Polynomial.eval_prod]
    simp
  set T_scaled : Polynomial ℝ :=
    Polynomial.C B * ((chebPoly M).comp
      (Polynomial.C (1 / a) * (Polynomial.X - Polynomial.C b)))
  obtain ⟨hcomp_deg, hcomp_lc⟩ := chebyshev_linear_affine_natDegree ha_ne M
  have hTs_deg : T_scaled.natDegree = M := by
    dsimp only [T_scaled]
    rw [Polynomial.natDegree_C_mul hB_pos.ne', hcomp_deg]
  have hTs_lc : T_scaled.leadingCoeff = 1 := by
    dsimp only [T_scaled]
    have hcomp_ne : ((chebPoly M).comp
        (Polynomial.C (1 / a) * (Polynomial.X - Polynomial.C b))) ≠ 0 := by
      intro h0
      have := congrArg Polynomial.leadingCoeff h0
      rw [hcomp_lc, Polynomial.leadingCoeff_zero] at this
      have hpos : 0 < (2 : ℝ) ^ (M - 1) * (1 / a) ^ M := by positivity
      linarith
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc]
    have hB_eq : B = (2 : ℝ) ^ (1 - (M : ℤ)) * a ^ M := by
      dsimp only [B, a]
      rw [show (1 - R₀) / 4 = ((1 - R₀) / 2) / 2 by ring, div_pow, ← mul_div_assoc,
        div_eq_mul_inv, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
      ring
    rw [hB_eq, mul_assoc, mul_left_comm (a ^ M), ← mul_pow, mul_one_div_cancel ha_ne, one_pow,
      mul_one, ← zpow_natCast (2 : ℝ) (M - 1), ← zpow_add₀ two_ne_zero]
    have hexp : (1 - (M : ℤ)) + ((M - 1 : ℕ) : ℤ) = 0 := by
      have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
      rw [Nat.cast_sub hM, Nat.cast_one]; ring
    rw [hexp, zpow_zero]
  by_contra hlt
  push Not at hlt
  have hlt' : ∀ x ∈ Set.Icc R₀ 1, |P.eval x| < B := fun x hx => by
    have h1 := hlt x hx
    rw [hP_eval x, Finset.abs_prod]
    exact h1
  set D : Polynomial ℝ := T_scaled - P
  have hnode_mem : ∀ k : ℕ, k ≤ M → a * Real.cos (k * Real.pi / M) + b ∈ Set.Icc R₀ 1 := fun k _ => by
    have hcos := Real.cos_mem_Icc (k * Real.pi / M)
    refine ⟨?_, ?_⟩ <;> dsimp only [a, b] <;> nlinarith [hcos.1, hcos.2, show (0 : ℝ) < 1 - R₀ by linarith]
  have hnode_eval : ∀ k : ℕ, k ≤ M →
      T_scaled.eval (a * Real.cos (k * Real.pi / M) + b) = (-1 : ℝ) ^ k * B := fun k _ => by
    dsimp only [T_scaled]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have harg : (1 / a) * (a * Real.cos (k * Real.pi / M) + b - b) = Real.cos (k * Real.pi / M) := by
      rw [add_sub_cancel_right]; field_simp [ha_ne]
    rw [harg, chebPoly_eval_cos]
    have hcos_k : Real.cos (M * (k * Real.pi / M)) = (-1 : ℝ) ^ k := by
      rw [show (M : ℝ) * (k * Real.pi / M) = k * Real.pi by field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast hM_ne]]
      exact Real.cos_nat_mul_pi k
    rw [hcos_k]; ring
  have hD_sign : ∀ k : ℕ, k ≤ M → 0 < (-1 : ℝ) ^ k * D.eval (a * Real.cos (k * Real.pi / M) + b) := by
    intro k hk
    have hmem := hnode_mem k hk
    have hP_abs := hlt' _ hmem
    have hT_eq := hnode_eval k hk
    dsimp only [D]
    rw [Polynomial.eval_sub, mul_sub, hT_eq, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩,
      one_mul]
    have h_le : (-1 : ℝ) ^ k * P.eval (a * Real.cos (k * Real.pi / M) + b) ≤
        |P.eval (a * Real.cos (k * Real.pi / M) + b)| := by
      calc (-1 : ℝ) ^ k * P.eval (a * Real.cos (k * Real.pi / M) + b)
          ≤ |(-1 : ℝ) ^ k * P.eval (a * Real.cos (k * Real.pi / M) + b)| := le_abs_self _
        _ = |P.eval (a * Real.cos (k * Real.pi / M) + b)| := by rw [abs_mul, abs_neg_one_pow, one_mul]
    linarith
  have hD_ne0 : D ≠ 0 := by
    intro h0
    have h0' := hD_sign 0 (Nat.zero_le M)
    rw [h0, Polynomial.eval_zero, mul_zero] at h0'
    exact lt_irrefl 0 h0'
  have hD_deg : D.natDegree < M := by
    have hle : D.natDegree ≤ M := (Polynomial.natDegree_sub_le _ _).trans (max_le hTs_deg.le hP_deg.le)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hcoeff : D.coeff M = 0 := by
      dsimp only [D]
      rw [Polynomial.coeff_sub, show T_scaled.coeff M = 1 by rw [← hTs_deg, ← Polynomial.leadingCoeff, hTs_lc],
        show P.coeff M = 1 by rw [← hP_deg, ← Polynomial.leadingCoeff, hP_monic.leadingCoeff], sub_self]
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hD_ne0
    rw [Polynomial.leadingCoeff, heq, hcoeff] at hlc
    exact hlc rfl
  have h_roots : ∀ k : ℕ, k < M →
      ∃ y ∈ Set.Ioo (a * Real.cos ((k + 1 : ℕ) * Real.pi / M) + b)
        (a * Real.cos ((k : ℕ) * Real.pi / M) + b), D.eval y = 0 := by
    intro k hk
    set x_lo := a * Real.cos ((k + 1 : ℕ) * Real.pi / M) + b
    set x_hi := a * Real.cos ((k : ℕ) * Real.pi / M) + b
    have hθ_lo : 0 ≤ (k : ℝ) * Real.pi / M := by positivity
    have hθ_hi : ((k + 1 : ℕ) : ℝ) * Real.pi / M ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    have hθ_lt : (k : ℝ) * Real.pi / M < ((k + 1 : ℕ) : ℝ) * Real.pi / M := by
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      push_cast; linarith [Real.pi_pos]
    have hcos_lt : Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi / M) < Real.cos ((k : ℝ) * Real.pi / M) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hθ_lo hθ_hi hθ_lt
    have hx_lt : x_lo < x_hi := by dsimp only [x_lo, x_hi]; nlinarith [ha_pos, hcos_lt]
    have hs_hi := hD_sign k hk.le
    have hs_lo := hD_sign (k + 1) hk
    have hprod_neg : D.eval x_lo * D.eval x_hi < 0 := by
      have hk1 : ((-1 : ℝ) ^ (k + 1)) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
      rw [hk1] at hs_lo
      rcases neg_one_pow_eq_or ℝ k with hk_pos | hk_neg
      · rw [hk_pos, one_mul] at hs_hi; rw [hk_pos, neg_one_mul] at hs_lo
        exact mul_neg_of_neg_of_pos (by linarith) hs_hi
      · rw [hk_neg, neg_one_mul] at hs_hi; rw [hk_neg, neg_neg, one_mul] at hs_lo
        exact mul_neg_of_pos_of_neg hs_lo (by linarith)
    have hx_lo_ne0 : D.eval x_lo ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    rcases lt_or_gt_of_ne hx_lo_ne0 with h_neg | h_pos
    · have h_pos_hi : 0 < D.eval x_hi := by nlinarith
      obtain ⟨y, hy_mem, hy0⟩ := intermediate_value_Ioo hx_lt.le D.continuous.continuousOn
        ⟨h_neg, h_pos_hi⟩
      exact ⟨y, hy_mem, hy0⟩
    · have h_neg_hi : D.eval x_hi < 0 := by nlinarith
      obtain ⟨y, hy_mem, hy0⟩ := intermediate_value_Ioo' hx_lt.le D.continuous.continuousOn
        ⟨h_neg_hi, h_pos⟩
      exact ⟨y, hy_mem, hy0⟩
  choose y hy_mem hy_zero using h_roots
  have hinj : Function.Injective (fun k : Fin M => y k.1 k.2) := by
    intro i j hij
    by_contra hne
    have hlt_or_gt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hmono : ∀ a₁ a₂ : ℕ, a₁ ≤ a₂ → a₂ ≤ M →
        a * Real.cos ((a₂ : ℝ) * Real.pi / M) + b ≤ a * Real.cos ((a₁ : ℝ) * Real.pi / M) + b := by
      intro a₁ a₂ ha₁₂ ha₂M
      have hcos_le : Real.cos ((a₂ : ℝ) * Real.pi / M) ≤ Real.cos ((a₁ : ℝ) * Real.pi / M) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by
          rw [div_le_iff₀ (by positivity)]
          have : (a₂ : ℝ) ≤ M := by exact_mod_cast ha₂M
          nlinarith [Real.pi_pos]) (by gcongr)
      nlinarith [ha_pos, hcos_le]
    rcases hlt_or_gt with h_ij | h_ji
    · have h1 := (hy_mem i.1 i.2).1
      have h2 := (hy_mem j.1 j.2).2
      have h3 := hmono (i.1 + 1) j.1 h_ij j.2.le
      dsimp only at hij
      rw [hij] at h1
      linarith
    · have h1 := (hy_mem j.1 j.2).1
      have h2 := (hy_mem i.1 i.2).2
      have h3 := hmono (j.1 + 1) i.1 h_ji i.2.le
      dsimp only at hij
      rw [← hij] at h1
      linarith
  have hcard : M ≤ D.roots.toFinset.card := by
    have hsub : Finset.univ.image (fun k : Fin M => y k.1 k.2) ⊆ D.roots.toFinset := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne0]
      exact hy_zero k.1 k.2
    calc M = (Finset.univ : Finset (Fin M)).card := (Finset.card_fin M).symm
      _ = (Finset.univ.image (fun k : Fin M => y k.1 k.2)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub
  have hcard_le : D.roots.toFinset.card ≤ D.natDegree :=
    (Multiset.toFinset_card_le D.roots).trans (Polynomial.card_roots' D)
  linarith

#print axioms chebyshev_minimax_gap_on_Icc

end
end ExactFlickerTheorem.RiemannHypothesis.Research.ChebyshevMinimaxEngine
