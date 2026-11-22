module

public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CubicJensenHyperbolicityBridge

open Complex
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH7c`): EXACT DEGREE-3 CUBIC JENSEN HYPERBOLICITY ↔ Δ_3 ≥ 0
--                      (EXACT CUBIC COMPANION TO `#123` DEGREE-2 TURÁN!)
-- ============================================================================

/-- Exact cubic Jensen discriminant `Δ_3(γ, n)` for
    `J^{3,n}(X) = γ_n + 3 γ_{n+1} X + 3 γ_{n+2} X^2 + γ_{n+3} X^3`:
    `Δ_3 = 4 (γ_{n+1}^2 - γ_n γ_{n+2})(γ_{n+2}^2 - γ_{n+1} γ_{n+3}) - (γ_n γ_{n+3} - γ_{n+1} γ_{n+2})^2`. -/
def jensenCubicDisc (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  4 * (γ (n + 1) ^ 2 - γ n * γ (n + 2)) * (γ (n + 2) ^ 2 - γ (n + 1) * γ (n + 3)) -
    (γ n * γ (n + 3) - γ (n + 1) * γ (n + 2)) ^ 2

/-- **`GRH7c.1` (Exact Degree-3 Cubic Jensen Hyperbolicity `↔ jensenCubicDisc γ n ≥ 0`):**
    Complete elementary depressed-cubic characterization (exact cubic companion to `#123`'s
    `jensenPoly_deg2_hyperbolic_iff_turan`) using only IVT, `Real.sqrt`, and ring identities —
    zero `Splits`/`Multiset`/`Complex.exists_root` dependencies! -/
theorem jensenPoly_deg3_hyperbolic_iff_disc_nonneg {γ : ℕ → ℝ} {n : ℕ} (h_lead : γ (n + 3) ≠ 0) :
    IsHyperbolicRealPoly (jensenPoly γ 3 n) ↔ 0 ≤ jensenCubicDisc γ n := by
  set a0 := γ n; set a1 := γ (n + 1); set a2 := γ (n + 2); set a3 := γ (n + 3)
  set p : ℝ := a1 * a3 - a2 ^ 2
  set q : ℝ := (a0 * a3 ^ 2 - 3 * a1 * a2 * a3 + 2 * a2 ^ 3) / 2
  have hlead_c : (a3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h_lead
  have heval : ∀ z : ℂ, Polynomial.aeval z (jensenPoly γ 3 n) =
      (a0 : ℂ) + 3 * (a1 : ℂ) * z + 3 * (a2 : ℂ) * z ^ 2 + (a3 : ℂ) * z ^ 3 := fun z => by
    unfold jensenPoly
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.add_zero]
    have hc0 : (Nat.choose 3 0 : ℝ) = 1 := by norm_num
    have hc1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
    have hc2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
    have hc3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num
    simp only [hc0, hc1, hc2, hc3, pow_zero, pow_one, map_add, map_mul, map_pow, map_one,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, real_smul]
    dsimp only [a0, a1, a2, a3]; push_cast; ring
  have hdep_id : ∀ z : ℂ,
      ((a3 : ℂ) * z + (a2 : ℂ)) ^ 3 + 3 * (p : ℂ) * ((a3 : ℂ) * z + (a2 : ℂ)) + 2 * (q : ℂ) =
        (a3 : ℂ) ^ 2 * Polynomial.aeval z (jensenPoly γ 3 n) := fun z => by
    rw [heval z]; dsimp only [p, q]; push_cast; ring
  have hcardano : 4 * (p ^ 3 + q ^ 2) = -(a3 ^ 2 * jensenCubicDisc γ n) := by
    unfold jensenCubicDisc; dsimp only [a0, a1, a2, a3, p, q]; ring
  have hdep_hyp : IsHyperbolicRealPoly (jensenPoly γ 3 n) ↔
      ∀ y : ℂ, y ^ 3 + 3 * (p : ℂ) * y + 2 * (q : ℂ) = 0 → y.im = 0 := by
    constructor
    · intro hhyp y hy
      let z : ℂ := (y - (a2 : ℂ)) / (a3 : ℂ)
      have hz_eq : (a3 : ℂ) * z + (a2 : ℂ) = y := by dsimp only [z]; field_simp [hlead_c]; ring
      have haev : Polynomial.aeval z (jensenPoly γ 3 n) = 0 := by
        have h := hdep_id z; rw [hz_eq, hy] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hlead_c)
      have hzim := hhyp z haev
      have hy_im : y.im = a3 * z.im := by rw [← hz_eq]; simp
      rw [hy_im, hzim, mul_zero]
    · intro hdep z hz
      have hy0 : ((a3 : ℂ) * z + (a2 : ℂ)) ^ 3 + 3 * (p : ℂ) * ((a3 : ℂ) * z + (a2 : ℂ)) + 2 * (q : ℂ) = 0 := by
        rw [hdep_id z, hz, mul_zero]
      have hyim := hdep _ hy0
      rw [show ((a3 : ℂ) * z + (a2 : ℂ)).im = a3 * z.im by simp] at hyim
      exact (mul_eq_zero.mp hyim).resolve_left h_lead
  rw [hdep_hyp]
  have hdisc_iff : 0 ≤ jensenCubicDisc γ n ↔ p ^ 3 + q ^ 2 ≤ 0 := by
    have ha3_pos : 0 < a3 ^ 2 := sq_pos_of_ne_zero h_lead
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hdisc_iff]
  constructor
  · -- `→`: Find one real root `r₁` via IVT, factor out `(Y - r₁)`, check quadratic discriminant `D ≥ 0`
    intro hdep
    let f : ℝ → ℝ := fun x => x ^ 3 + 3 * p * x + 2 * q
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    let M : ℝ := 1 + 3 * |p| + 2 * |q|
    have hM1 : 1 ≤ M := by dsimp only [M]; linarith [abs_nonneg p, abs_nonneg q]
    have hM_sq : 1 + 3 * |p| + 2 * |q| ≤ M ^ 2 := by nlinarith
    have hM_cb : M + 3 * |p| * M + 2 * |q| * M ≤ M ^ 3 := by nlinarith
    have hf_pos : 0 < f M := by
      dsimp only [f]
      have hpM : -(3 * |p| * M) ≤ 3 * p * M := by nlinarith [neg_abs_le p]
      have hqM : -(2 * |q| * M) ≤ 2 * q := by nlinarith [neg_abs_le q, abs_nonneg q]
      linarith
    have hf_neg : f (-M) < 0 := by
      dsimp only [f]
      have hpM : 3 * p * (-M) ≤ 3 * |p| * M := by nlinarith [neg_abs_le p, le_abs_self p]
      have hqM : 2 * q ≤ 2 * |q| * M := by nlinarith [le_abs_self q, abs_nonneg q]
      have hneg_cb : (-M) ^ 3 = -(M ^ 3) := by ring
      linarith
    obtain ⟨r1, _, hr1⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hf_cont.continuousOn
      ⟨hf_neg.le, hf_pos.le⟩
    dsimp only [f] at hr1
    set D : ℝ := -3 * r1 ^ 2 - 12 * p
    have hD_nn : 0 ≤ D := by
      by_contra hD_neg
      have hnegD : 0 < -D := by linarith
      let y : ℂ := ((-r1 / 2 : ℝ) : ℂ) + ((Real.sqrt (-D) / 2 : ℝ) : ℂ) * Complex.I
      have hy0 : y ^ 3 + 3 * (p : ℂ) * y + 2 * (q : ℂ) = 0 := by
        have hfac : y ^ 3 + 3 * (p : ℂ) * y + 2 * (q : ℂ) =
            (y - (r1 : ℂ)) * (y ^ 2 + (r1 : ℂ) * y + ((r1 ^ 2 + 3 * p : ℝ) : ℂ)) := by
          have hr1C : (r1 : ℂ) ^ 3 + 3 * (p : ℂ) * (r1 : ℂ) + 2 * (q : ℂ) = 0 := by exact_mod_cast hr1
          push_cast; linear_combination hr1C
        rw [hfac]
        have hquad : y ^ 2 + (r1 : ℂ) * y + ((r1 ^ 2 + 3 * p : ℝ) : ℂ) = 0 := by
          have hsq : ((Real.sqrt (-D) : ℂ)) ^ 2 = ((-D : ℝ) : ℂ) := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt hnegD.le]
          dsimp only [y, D] at hsq ⊢
          push_cast at hsq ⊢
          linear_combination ((1 / 4 : ℂ) * Complex.I ^ 2) * hsq + ((3 * (r1 : ℂ) ^ 2 + 12 * (p : ℂ)) / 4) * Complex.I_sq
        rw [hquad, mul_zero]
      have him := hdep y hy0
      rw [show y.im = Real.sqrt (-D) / 2 by dsimp only [y]; simp] at him
      linarith [Real.sqrt_pos.mpr hnegD]
    let r2 : ℝ := (-r1 + Real.sqrt D) / 2
    let r3 : ℝ := (-r1 - Real.sqrt D) / 2
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
    have hvieta : -108 * (p ^ 3 + q ^ 2) = ((r1 - r2) * (r2 - r3) * (r3 - r1)) ^ 2 := by
      have hs1 : r1 + r2 + r3 = 0 := by dsimp only [r2, r3]; ring
      have hs2 : r1 * r2 + r2 * r3 + r3 * r1 = 3 * p := by
        dsimp only [r2, r3, D] at hsqD ⊢; linear_combination -(1 / 4 : ℝ) * hsqD
      have hs3 : -(r1 * r2 * r3) = 2 * q := by
        dsimp only [r2, r3, D] at hsqD ⊢; linear_combination (r1 / 4) * hsqD - hr1
      have hpoly : -108 * (p ^ 3 + q ^ 2) = -4 * (3 * p) ^ 3 - 27 * (2 * q) ^ 2 := by ring
      rw [hpoly, ← hs2, ← hs3]
      have hr3_eq : r3 = -(r1 + r2) := by linarith
      rw [hr3_eq]; ring
    nlinarith [sq_nonneg ((r1 - r2) * (r2 - r3) * (r3 - r1))]
  · -- `←`: `p^3 + q^2 ≤ 0` ⇒ all complex roots of `Y^3 + 3pY + 2q = 0` are real
    intro hpq y hy
    have hp_nonpos : p ≤ 0 := by
      by_contra hpos
      have hp0 : 0 < p := lt_of_not_ge hpos
      linarith [pow_pos hp0 3, sq_nonneg q]
    rcases eq_or_lt_of_le hp_nonpos with hp0 | hp_neg
    · have hq0 : q = 0 := by
        rw [hp0] at hpq; nlinarith [sq_nonneg q]
      rw [hp0, hq0] at hy; simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at hy
      have hy0 : y = 0 := by
        rw [pow_succ, sq, mul_eq_zero, mul_eq_zero] at hy
        rcases hy with (h | h) | h <;> exact h
      rw [hy0, Complex.zero_im]
    · set a : ℝ := Real.sqrt (-p)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
      have ha_sq : a ^ 2 = -p := Real.sq_sqrt (by linarith)
      have hq_sq : q ^ 2 ≤ a ^ 6 := by
        have h1 : (-p) ^ 3 = a ^ 6 := by rw [← ha_sq]; ring
        linarith [show (-p) ^ 3 = -(p ^ 3) by ring]
      have hq_abs : -(a ^ 3) ≤ q ∧ q ≤ a ^ 3 := by
        have h1 : (q - a ^ 3) * (q + a ^ 3) ≤ 0 := by nlinarith [show (a ^ 3) ^ 2 = a ^ 6 by ring]
        constructor <;> nlinarith [pow_pos ha_pos 3]
      rcases eq_or_lt_of_le hq_abs.2 with hq_pos_eq | hq_lt
      · have hfac : y ^ 3 + 3 * (p : ℂ) * y + 2 * (q : ℂ) =
            (y - (a : ℂ)) ^ 2 * (y + 2 * (a : ℂ)) := by
          have hpC : (p : ℂ) = -((a : ℂ) ^ 2) := by exact_mod_cast (by linarith : p = -(a ^ 2))
          have hqC : (q : ℂ) = (a : ℂ) ^ 3 := by exact_mod_cast hq_pos_eq
          rw [hpC, hqC]; ring
        rw [hfac, mul_eq_zero] at hy
        rcases hy with h1 | h2
        · rw [sq, mul_self_eq_zero] at h1
          rw [sub_eq_zero.mp h1, Complex.ofReal_im]
        · have heq : y = -(2 * (a : ℂ)) := eq_neg_of_add_eq_zero_left h2
          rw [heq]; simp
      · rcases eq_or_lt_of_le hq_abs.1 with hq_eq | hq_gt
        · have hfac : y ^ 3 + 3 * (p : ℂ) * y + 2 * (q : ℂ) =
              (y + (a : ℂ)) ^ 2 * (y - 2 * (a : ℂ)) := by
            have hpC : (p : ℂ) = -((a : ℂ) ^ 2) := by exact_mod_cast (by linarith : p = -(a ^ 2))
            have hqC : (q : ℂ) = -((a : ℂ) ^ 3) := by exact_mod_cast (by linarith : q = -(a ^ 3))
            rw [hpC, hqC]; ring
          rw [hfac, mul_eq_zero] at hy
          rcases hy with h1 | h2
          · rw [sq, mul_self_eq_zero] at h1
            rw [eq_neg_of_add_eq_zero_left h1]; simp
          · have heq : y = 2 * (a : ℂ) := sub_eq_zero.mp h2
            rw [heq]; simp
        · -- 3 strictly distinct real roots in `(-2a, -a)`, `(-a, a)`, `(a, 2a)` via IVT
          let f : ℝ → ℝ := fun x => x ^ 3 + 3 * p * x + 2 * q
          have hf_cont : Continuous f := by dsimp only [f]; fun_prop
          have hf_m2a : f (-2 * a) < 0 := by
            dsimp only [f]; have : (-2 * a) ^ 3 + 3 * p * (-2 * a) = -2 * a ^ 3 := by nlinarith
            linarith
          have hf_ma : 0 < f (-a) := by
            dsimp only [f]; have : (-a) ^ 3 + 3 * p * (-a) = 2 * a ^ 3 := by nlinarith
            linarith
          have hf_pa : f a < 0 := by
            dsimp only [f]; have : a ^ 3 + 3 * p * a = -2 * a ^ 3 := by nlinarith
            linarith
          have hf_p2a : 0 < f (2 * a) := by
            dsimp only [f]; have : (2 * a) ^ 3 + 3 * p * (2 * a) = 2 * a ^ 3 := by nlinarith
            linarith
          obtain ⟨r1, hr1_mem, hr1⟩ := intermediate_value_Icc (by linarith : -2 * a ≤ -a) hf_cont.continuousOn
            ⟨hf_m2a.le, hf_ma.le⟩
          obtain ⟨r2, hr2_mem, hr2⟩ := intermediate_value_Icc' (by linarith : -a ≤ a) hf_cont.continuousOn
            ⟨hf_pa.le, hf_ma.le⟩
          obtain ⟨r3, hr3_mem, hr3⟩ := intermediate_value_Icc (by linarith : a ≤ 2 * a) hf_cont.continuousOn
            ⟨hf_pa.le, hf_p2a.le⟩
          have hr1_lt : r1 < -a := lt_of_le_of_ne hr1_mem.2 fun h => by rw [h] at hr1; linarith
          have hr2_gt : -a < r2 := lt_of_le_of_ne hr2_mem.1 fun h => by rw [← h] at hr2; linarith
          have hr2_lt : r2 < a := lt_of_le_of_ne hr2_mem.2 fun h => by rw [h] at hr2; linarith
          have hr3_gt : a < r3 := lt_of_le_of_ne hr3_mem.1 fun h => by rw [← h] at hr3; linarith
          dsimp only [f] at hr1 hr2 hr3
          have h12 : r2 ^ 2 + r1 * r2 + r1 ^ 2 + 3 * p = 0 := by
            have h := show (r2 - r1) * (r2 ^ 2 + r1 * r2 + r1 ^ 2 + 3 * p) = 0 by linear_combination hr2 - hr1
            exact (mul_eq_zero.mp h).resolve_left (by linarith)
          have h23 : r3 ^ 2 + r2 * r3 + r2 ^ 2 + 3 * p = 0 := by
            have h := show (r3 - r2) * (r3 ^ 2 + r2 * r3 + r2 ^ 2 + 3 * p) = 0 by linear_combination hr3 - hr2
            exact (mul_eq_zero.mp h).resolve_left (by linarith)
          have hsum0 : r1 + r2 + r3 = 0 := by
            have h := show (r3 - r1) * (r1 + r2 + r3) = 0 by linear_combination h23 - h12
            exact (mul_eq_zero.mp h).resolve_left (by linarith)
          have h3p : 3 * p = r1 * r2 + r2 * r3 + r3 * r1 := by
            have hr3e : r3 = -(r1 + r2) := by linarith
            rw [hr3e]; linear_combination h12
          have h2q : 2 * q = -(r1 * r2 * r3) := by
            have hr3e : r3 = -(r1 + r2) := by linarith
            rw [hr3e]; linear_combination hr1 - r1 * h12
          have hfac : y ^ 3 + 3 * (p : ℂ) * y + 2 * (q : ℂ) =
              (y - (r1 : ℂ)) * (y - (r2 : ℂ)) * (y - (r3 : ℂ)) := by
            have hs0C : (r1 : ℂ) + (r2 : ℂ) + (r3 : ℂ) = 0 := by exact_mod_cast hsum0
            have h3pC : 3 * (p : ℂ) = (r1 : ℂ) * (r2 : ℂ) + (r2 : ℂ) * (r3 : ℂ) + (r3 : ℂ) * (r1 : ℂ) := by
              exact_mod_cast h3p
            have h2qC : 2 * (q : ℂ) = -((r1 : ℂ) * (r2 : ℂ) * (r3 : ℂ)) := by exact_mod_cast h2q
            rw [h3pC, h2qC]; linear_combination (y ^ 2) * hs0C
          rw [hfac, mul_eq_zero, mul_eq_zero] at hy
          rcases hy with (h1 | h2) | h3
          · rw [sub_eq_zero.mp h1, Complex.ofReal_im]
          · rw [sub_eq_zero.mp h2, Complex.ofReal_im]
          · rw [sub_eq_zero.mp h3, Complex.ofReal_im]

end

#print axioms jensenPoly_deg3_hyperbolic_iff_disc_nonneg

end ExactFlickerTheorem.RiemannHypothesis.Research.CubicJensenHyperbolicityBridge
