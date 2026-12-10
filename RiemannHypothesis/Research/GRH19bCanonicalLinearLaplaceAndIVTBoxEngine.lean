module

public import Mathlib.Algebra.Polynomial.Derivative
public import RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims

@[expose] public section

/-!
# `GRH19b` Canonical Linear-Laplace Identities & Pure-Integer IVT Box Hyperbolicity Engine
1. Exact all-degree Hermite ODE (`∀ d ≥ 1`): `H_d''' + d X H_d = d (X^2 - (d-1)) H_{d-1}` and root corollary.
2. Exact all-degree canonical `δ_1`-cancellation (`∀ d ≥ 1`): `g_1 + (1/4) d_{2,1} = (1/3) H_d''' + (d-1) H_d'`.
3. Zero-negative-power binomial expansion, outer tails, Order-3 Taylor remainder & log-space strict convexity.
4. Airtight universal pure-integer IVT coefficient-box engine (`T2-AUDIT-01` fix), finite/infinite box transfer
   theorems, and reusable dyadic moment-box IVT verifier for `jensenPoly γ d n`.
-/

-- ============================================================================
-- SECTION 1: EXACT ALL-DEGREE HERMITE DERIVATIVE & 3RD-ORDER ODE (`∀ d ≥ 1`)
-- ============================================================================

/-- Appell derivative identity for probabilist's Hermite polynomials: `H_{d+1}' = (d + 1) H_d`. -/
theorem hermiteProbPoly_derivative (d : ℕ) :
    Polynomial.derivative (hermiteProbPoly (d + 1)) = Polynomial.C ((d + 1 : ℕ) : ℝ) * hermiteProbPoly d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp only [hermiteProbPoly, Polynomial.derivative_X, Nat.zero_add, Nat.cast_one, map_one, mul_one]
    | 1 =>
      change Polynomial.derivative (Polynomial.X * hermiteProbPoly 1 - Polynomial.C ((1 : ℕ) : ℝ) * hermiteProbPoly 0) = _
      simp only [hermiteProbPoly, Nat.cast_add, Nat.cast_one, map_add, map_one, one_mul, mul_one,
        Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero]; ring
    | m + 2 =>
      have ih1 := ih (m + 1) (Nat.lt_succ_self (m + 1)); have ih0 := ih m (Nat.lt_succ_of_lt (Nat.lt_succ_self m))
      have hrec2 : hermiteProbPoly (m + 3) = Polynomial.X * hermiteProbPoly (m + 2) - Polynomial.C ((m + 2 : ℕ) : ℝ) * hermiteProbPoly (m + 1) := rfl
      have hrec1 : hermiteProbPoly (m + 2) = Polynomial.X * hermiteProbPoly (m + 1) - Polynomial.C ((m + 1 : ℕ) : ℝ) * hermiteProbPoly m := rfl
      rw [hrec2, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_C_mul, ih1, ih0]
      have hC_add : Polynomial.C ((m + 3 : ℕ) : ℝ) = (1 : Polynomial ℝ) + Polynomial.C ((m + 2 : ℕ) : ℝ) := by
        rw [← map_one Polynomial.C, ← map_add]; congr 1; push_cast; ring
      calc hermiteProbPoly (m + 2) + Polynomial.X * (Polynomial.C ((m + 2 : ℕ) : ℝ) * hermiteProbPoly (m + 1)) -
            Polynomial.C ((m + 2 : ℕ) : ℝ) * (Polynomial.C ((m + 1 : ℕ) : ℝ) * hermiteProbPoly m)
          = hermiteProbPoly (m + 2) + Polynomial.C ((m + 2 : ℕ) : ℝ) *
              (Polynomial.X * hermiteProbPoly (m + 1) - Polynomial.C ((m + 1 : ℕ) : ℝ) * hermiteProbPoly m) := by ring
        _ = hermiteProbPoly (m + 2) + Polynomial.C ((m + 2 : ℕ) : ℝ) * hermiteProbPoly (m + 2) := by rw [← hrec1]
        _ = Polynomial.C ((m + 3 : ℕ) : ℝ) * hermiteProbPoly (m + 2) := by rw [hC_add]; ring

/-- Exact 2nd-order Hermite ODE in `ℝ[X]`: `H_d'' = X * H_d' - d * H_d` (`∀ d : ℕ`). -/
theorem hermiteProbPoly_second_ode (d : ℕ) :
    Polynomial.derivative^[2] (hermiteProbPoly d) =
      Polynomial.X * Polynomial.derivative (hermiteProbPoly d) - Polynomial.C (d : ℝ) * hermiteProbPoly d := by
  match d with
  | 0 => simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hermiteProbPoly,
      Polynomial.derivative_one, Nat.cast_zero, map_zero, mul_zero, zero_mul, sub_self]
  | 1 => simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hermiteProbPoly,
      Polynomial.derivative_X, Polynomial.derivative_one, Nat.cast_one, map_one, mul_one, one_mul, sub_self]
  | k + 2 =>
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [hermiteProbPoly_derivative (k + 1), Polynomial.derivative_C_mul, hermiteProbPoly_derivative k]
    have hrec : hermiteProbPoly (k + 2) = Polynomial.X * hermiteProbPoly (k + 1) - Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteProbPoly k := rfl
    rw [hrec]; ring

/-- **Exact All-Degree 3rd-Order Hermite ODE (`∀ d ≥ 1`):** `H_d''' + d (X H_d) = d ((X^2 - (d - 1)) H_{d-1})`. -/
theorem hermiteProbPoly_third_ode (d : ℕ) (hd : 1 ≤ d) :
    Polynomial.derivative^[3] (hermiteProbPoly d) + Polynomial.C (d : ℝ) * (Polynomial.X * hermiteProbPoly d) =
    Polynomial.C (d : ℝ) * ((Polynomial.X ^ 2 - Polynomial.C ((d : ℝ) - 1)) * hermiteProbPoly (d - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  rw [Nat.add_sub_cancel, Function.iterate_succ_apply' Polynomial.derivative 2 _, hermiteProbPoly_second_ode (k + 1),
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_C_mul,
    show Polynomial.derivative (Polynomial.derivative (hermiteProbPoly (k + 1))) =
      Polynomial.derivative^[2] (hermiteProbPoly (k + 1)) by simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq],
    hermiteProbPoly_second_ode (k + 1), hermiteProbPoly_derivative k,
    show Polynomial.C (((k + 1 : ℕ) : ℝ) - 1) = Polynomial.C ((k + 1 : ℕ) : ℝ) - 1 by rw [map_sub, map_one]]; ring

/-- **Root-Extremum Corollary (`∀ d ≥ 1`):** At any root `x₀` of `H_{d-1}`, `H_d'''(x₀) = -d * x₀ * H_d(x₀)`. -/
theorem hermiteProbPoly_third_deriv_at_prev_root {d : ℕ} (hd : 1 ≤ d) {x₀ : ℝ}
    (hroot : (hermiteProbPoly (d - 1)).eval x₀ = 0) :
    (Polynomial.derivative^[3] (hermiteProbPoly d)).eval x₀ = -(d : ℝ) * x₀ * (hermiteProbPoly d).eval x₀ := by
  have hev := congrArg (Polynomial.eval x₀) (hermiteProbPoly_third_ode d hd)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hroot, mul_zero] at hev; linarith

-- ============================================================================
-- SECTION 2: EXACT ALL-DEGREE CANONICAL `δ_1`-CANCELLATION IDENTITY (`∀ d ≥ 1`)
-- ============================================================================

private theorem fallProd_props (k : ℕ) :
    let F : Polynomial ℝ := ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (r : ℝ))
    F.Monic ∧ F.natDegree = k ∧ (∀ j < k, F.eval (j : ℝ) = 0) ∧
    (1 ≤ k → F.coeff (k - 1) = -(((k - 1) * k : ℕ) : ℝ) / 2) := by
  induction k with
  | zero => exact ⟨by simp, by simp, fun _ hj => absurd hj (Nat.not_lt_zero _), fun h => absurd h (Nat.not_succ_le_zero 0)⟩
  | succ m ih =>
    dsimp only at ih ⊢; set Fm : Polynomial ℝ := ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C (r : ℝ))
    rw [Finset.prod_range_succ]
    refine ⟨ih.1.mul (Polynomial.monic_X_sub_C _),
      by rw [ih.1.natDegree_mul' (Polynomial.monic_X_sub_C _).ne_zero, ih.2.1, Polynomial.natDegree_X_sub_C],
      fun j hj => by rw [Polynomial.eval_mul]; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                     · rw [ih.2.2.1 j hlt, zero_mul]
                     · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero],
      fun _ => by
        rw [Nat.add_sub_cancel, show Fm * (Polynomial.X - Polynomial.C (m : ℝ)) = Polynomial.X * Fm - Polynomial.C (m : ℝ) * Fm by ring,
          Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hlead : Fm.coeff m = 1 := by rw [← ih.2.1]; exact ih.1.leadingCoeff
        cases m with
        | zero => rw [Polynomial.coeff_X_mul_zero, hlead]; simp
        | succ p => have hih := ih.2.2.2 (Nat.succ_pos p); rw [Nat.add_sub_cancel] at hih; rw [Polynomial.coeff_X_mul, hlead, hih]; push_cast; ring⟩

/-- Order-`m` forward difference of any polynomial of degree `≤ m + 1`. -/
theorem finDiff_poly_eval_deg_succ (P : Polynomial ℝ) (m : ℕ) (hdeg : P.natDegree ≤ m + 1) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * P.eval (j : ℝ) =
      (Nat.factorial m : ℝ) * (P.coeff m + ((m * (m + 1) : ℕ) : ℝ) / 2 * P.coeff (m + 1)) := by
  set F : Polynomial ℝ := ∏ r ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (r : ℝ))
  have hF := fallProd_props (m + 1); dsimp only at hF; set Q : Polynomial ℝ := P - Polynomial.C (P.coeff (m + 1)) * F
  have hFlead : F.coeff (m + 1) = 1 := by rw [← hF.2.1]; exact hF.1.leadingCoeff
  have hQdeg : Q.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    dsimp only [Q]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hgt | heq
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (lt_of_le_of_lt hdeg hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := F) (by rw [hF.2.1]; exact hgt), mul_zero, sub_self]
    · rw [← heq, hFlead, mul_one, sub_self]
  rw [Finset.sum_congr rfl fun j hj => by
        show _ = (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * Q.eval (j : ℝ)
        dsimp only [Q]; rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hF.2.2.1 j (Finset.mem_range.mp hj), mul_zero, sub_zero],
      (finDiff_poly_eval Q m).2 hQdeg]
  have hFm : F.coeff m = -((m * (m + 1) : ℕ) : ℝ) / 2 := by simpa only [Nat.add_sub_cancel] using hF.2.2.2 (Nat.succ_pos m)
  dsimp only [Q]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hFm]; ring

private theorem two_mul_choose_two_real (k : ℕ) : 2 * (k.choose 2 : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) := by
  induction k with | zero => simp | succ m ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]; push_cast; linarith

private theorem six_mul_choose_three_real (k : ℕ) : 6 * (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  induction k with | zero => simp | succ m ih => rw [Nat.choose_succ_succ, Nat.cast_add]; have h2 := two_mul_choose_two_real m; push_cast; linarith

private theorem choose_succ_mul_real (n i : ℕ) :
    ((i + 1 : ℕ) : ℝ) * (n.choose (i + 1) : ℝ) = (n.choose i : ℝ) * ((n : ℝ) - (i : ℝ)) := by
  rcases lt_trichotomy i n with hlt | rfl | hgt
  · have hR : (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) = (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n i
    rw [Nat.cast_sub hlt.le] at hR; linarith
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i), Nat.cast_zero, mul_zero, sub_self, mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hgt), Nat.choose_eq_zero_of_lt hgt]; simp

private noncomputable def choose2ShiftProd (i q : ℕ) : Polynomial ℝ :=
  ∏ r ∈ Finset.range i, (Polynomial.X ^ 2 + Polynomial.C (2 * (q : ℝ) - 1) * Polynomial.X + Polynomial.C ((q : ℝ) ^ 2 - (q : ℝ) - 2 * (r : ℝ)))

private theorem choose2ShiftProd_props (i q : ℕ) :
    (choose2ShiftProd i q).Monic ∧ (choose2ShiftProd i q).natDegree = 2 * i ∧
    (∀ j : ℕ, (choose2ShiftProd i q).eval (j : ℝ) = (Nat.factorial i : ℝ) * (2 : ℝ) ^ i * ((((q + j).choose 2).choose i : ℕ) : ℝ)) ∧
    (1 ≤ i → (choose2ShiftProd i q).coeff (2 * i - 1) = (i : ℝ) * (2 * (q : ℝ) - 1)) := by
  induction i with
  | zero => exact ⟨by simp [choose2ShiftProd], by simp [choose2ShiftProd],
      fun j => by simp [choose2ShiftProd], fun h => absurd h (Nat.not_succ_le_zero 0)⟩
  | succ m ih =>
    set a : ℝ := 2 * (q : ℝ) - 1; set b : ℝ := (q : ℝ) ^ 2 - (q : ℝ) - 2 * (m : ℝ)
    set Q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b
    have hstep : choose2ShiftProd (m + 1) q = choose2ShiftProd m q * Q := by unfold choose2ShiftProd; exact Finset.prod_range_succ _ m
    have hQ_deg : Q.natDegree = 2 := by
      have hlow : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree < 2 := Nat.lt_succ_of_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le a _).trans (by rw [Polynomial.natDegree_X]))
          (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)))
      rw [show Q = Polynomial.X ^ 2 + (Polynomial.C a * Polynomial.X + Polynomial.C b) by dsimp only [Q]; ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hlow), Polynomial.natDegree_X_pow]
    have hQ_mon : Q.Monic := by
      change Q.coeff Q.natDegree = 1; rw [hQ_deg]; dsimp only [Q]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; simp
    rw [hstep]; refine ⟨ih.1.mul hQ_mon, by rw [ih.1.natDegree_mul' hQ_mon.ne_zero, ih.2.1, hQ_deg]; ring,
      fun j => by
        rw [Polynomial.eval_mul, ih.2.2.1 j, show Q.eval (j : ℝ) = 2 * ((((q + j).choose 2 : ℕ) : ℝ) - (m : ℝ)) by
          dsimp only [Q, a, b]; simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          have hch := two_mul_choose_two_real (q + j); push_cast at hch ⊢; linarith, Nat.factorial_succ, pow_succ]
        have hcs := choose_succ_mul_real ((q + j).choose 2) m; push_cast
        calc (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * ((((q + j).choose 2).choose m : ℕ) : ℝ) * (2 * ((((q + j).choose 2 : ℕ) : ℝ) - (m : ℝ)))
            = (Nat.factorial m : ℝ) * ((2 : ℝ) ^ m * 2) * (((((q + j).choose 2).choose m : ℕ) : ℝ) * ((((q + j).choose 2 : ℕ) : ℝ) - (m : ℝ))) := by ring
          _ = _ := by rw [← hcs]; push_cast; ring,
      fun _ => by
        rw [show choose2ShiftProd m q * Q = Polynomial.X * (Polynomial.X * choose2ShiftProd m q) +
            Polynomial.C a * (Polynomial.X * choose2ShiftProd m q) + Polynomial.C b * choose2ShiftProd m q by dsimp only [Q]; ring,
          show 2 * (m + 1) - 1 = 2 * m + 1 by rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.add_sub_cancel],
          Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
          show (choose2ShiftProd m q).coeff (2 * m) = 1 by rw [← ih.2.1]; exact ih.1.leadingCoeff,
          Polynomial.coeff_eq_zero_of_natDegree_lt (p := choose2ShiftProd m q) (by rw [ih.2.1]; exact Nat.lt_succ_self (2 * m)), mul_one, mul_zero, add_zero]
        cases m with
        | zero => rw [Nat.mul_zero, Polynomial.coeff_X_mul_zero, zero_add]; dsimp only [a]; simp
        | succ p => have hih := ih.2.2.2 (Nat.succ_pos p)
                    rw [show 2 * (p + 1) - 1 = 2 * p + 1 by rw [show 2 * (p + 1) = (2 * p + 1) + 1 by ring, Nat.add_sub_cancel]] at hih
                    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by ring, Polynomial.coeff_X_mul, hih]; dsimp only [a]; push_cast; ring⟩

/-- Exact `δ^{target_m}` coefficient polynomial of `∑_{k=0}^d C(d,k) w(k) (1 - δ^2)^{C(k,2)} (δ X - 1)^k`. -/
noncomputable def deltaCoeffPoly (d : ℕ) (w : ℕ → ℝ) (target_m : ℕ) : Polynomial ℝ :=
  ∑ q ∈ Finset.range (d + 1), Polynomial.C (if q ≤ target_m ∧ (target_m - q) % 2 = 0 then
    let i := (target_m - q) / 2
    (-1 : ℝ) ^ i * ∑ k ∈ Finset.Icc q d, (d.choose k : ℝ) * (k.choose q : ℝ) * (-1 : ℝ) ^ (k - q) * w k * (((k.choose 2).choose i : ℕ) : ℝ)
  else 0) * Polynomial.X ^ q

noncomputable def canonicalG1Poly (d : ℕ) : Polynomial ℝ := deltaCoeffPoly d (fun _ => 1) (d + 1)
noncomputable def canonicalD21Poly (d : ℕ) : Polynomial ℝ :=
  if 3 ≤ d then deltaCoeffPoly d (fun k => 4 * (k.choose 3 : ℝ)) (d - 3) else 0

private theorem coeff_deltaCoeffPoly (d : ℕ) (w : ℕ → ℝ) (target_m q : ℕ) :
    (deltaCoeffPoly d w target_m).coeff q = if q ≤ d ∧ q ≤ target_m ∧ (target_m - q) % 2 = 0 then
      let i := (target_m - q) / 2
      (-1 : ℝ) ^ i * ∑ k ∈ Finset.Icc q d, (d.choose k : ℝ) * (k.choose q : ℝ) * (-1 : ℝ) ^ (k - q) * w k * (((k.choose 2).choose i : ℕ) : ℝ)
    else 0 := by
  unfold deltaCoeffPoly; change Polynomial.lcoeff ℝ q _ = _; rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hqd : q ≤ d
  · rw [Finset.sum_eq_single q (fun b _ hbq => by simp only [Ne.symm hbq, ↓reduceIte])
      (fun hm => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hqd)) hm)]; simp only [hqd, true_and, ↓reduceIte]
  · simp only [hqd, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb => by simp only [show q ≠ b from fun h => hqd (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)), ↓reduceIte]

private theorem reindex_Icc_to_finDiff (d q : ℕ) (hqd : q ≤ d) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc q d, (d.choose k : ℝ) * (k.choose q : ℝ) * (-1 : ℝ) ^ (k - q) * f k =
      (d.choose q : ℝ) * (-1 : ℝ) ^ (d - q) *
        ∑ j ∈ Finset.range (d - q + 1), (-1 : ℝ) ^ ((d - q) - j) * ((d - q).choose j : ℝ) * f (q + j) := by
  set m := d - q; rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => k - q)
    (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right (Finset.mem_Icc.mp hk).2 q)))
    (fun k1 hk1 k2 hk2 heq => by have := Nat.sub_add_cancel (Finset.mem_Icc.mp hk1).1; have := Nat.sub_add_cancel (Finset.mem_Icc.mp hk2).1; linarith)
    (fun j hj => ⟨q + j, Finset.mem_Icc.mpr ⟨Nat.le_add_right q j, by
      have := Nat.sub_add_cancel hqd; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); linarith⟩, Nat.add_sub_cancel_left q j⟩) fun k hk => ?_
  have hqk := (Finset.mem_Icc.mp hk).1; have hkm : k - q ≤ m := Nat.sub_le_sub_right (Finset.mem_Icc.mp hk).2 q
  have hchR : (d.choose k : ℝ) * (k.choose q : ℝ) = (d.choose q : ℝ) * (m.choose (k - q) : ℝ) := by
    exact_mod_cast (by simpa [m] using Nat.choose_mul (n := d) hqk)
  have hsign : (-1 : ℝ) ^ (k - q) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - (k - q)) := by
    rw [← pow_add, show m + (m - (k - q)) = 2 * (m - (k - q)) + (k - q) by have := Nat.sub_add_cancel hkm; linarith,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [Nat.add_sub_of_le hqk, hchR, hsign]; ring

private theorem choose_eq_fact_div_real {d q : ℕ} (hqd : q ≤ d) :
    (d.choose q : ℝ) = (Nat.factorial d : ℝ) / ((Nat.factorial (d - q) : ℝ) * (Nat.factorial q : ℝ)) := by
  have h1 : (d.choose q : ℝ) * ((Nat.factorial (d - q) : ℝ) * (Nat.factorial q : ℝ)) = (Nat.factorial d : ℝ) := by
    exact_mod_cast (by rw [mul_comm (Nat.factorial (d - q)), ← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hqd)
  exact eq_div_of_mul_eq (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) h1

private theorem coeff_deriv_hermite {d : ℕ} (hd : 1 ≤ d) (q : ℕ) :
    (Polynomial.derivative (hermiteProbPoly d)).coeff q = if q ≤ d - 1 ∧ (d - 1 - q) % 2 = 0 then
      let r := (d - 1 - q) / 2
      (-1 : ℝ) ^ r * (Nat.factorial d : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial q : ℝ) * (2 : ℝ) ^ r) else 0 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  rw [Nat.add_sub_cancel, hermiteProbPoly_derivative d', Polynomial.coeff_C_mul, hermiteProbPoly_coeff_eq, hermiteProbCoeff]
  split_ifs with h; · rw [Nat.factorial_succ d']; push_cast; ring
  · ring

private theorem coeff_deriv3_hermite (d q : ℕ) :
    (Polynomial.derivative^[3] (hermiteProbPoly d)).coeff q = if 3 ≤ d ∧ q ≤ d - 3 ∧ (d - 3 - q) % 2 = 0 then
      let s := (d - 3 - q) / 2
      (-1 : ℝ) ^ s * (Nat.factorial d : ℝ) / ((Nat.factorial s : ℝ) * (Nat.factorial q : ℝ) * (2 : ℝ) ^ s) else 0 := by
  match d with
  | 0 => simp only [show ¬ (3 ≤ 0) by norm_num, false_and, ↓reduceIte, Function.iterate_succ_apply', Function.iterate_zero, id_eq, hermiteProbPoly, Polynomial.derivative_one, Polynomial.derivative_zero, Polynomial.coeff_zero]
  | 1 => simp only [show ¬ (3 ≤ 1) by norm_num, false_and, ↓reduceIte, Function.iterate_succ_apply', Function.iterate_zero, id_eq, hermiteProbPoly, Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_zero, Polynomial.coeff_zero]
  | 2 => simp only [show ¬ (3 ≤ 2) by norm_num, false_and, ↓reduceIte, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
         rw [hermiteProbPoly_derivative 1, Polynomial.derivative_C_mul, hermiteProbPoly_derivative 0, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
         simp only [hermiteProbPoly, Polynomial.derivative_one, mul_zero, Polynomial.coeff_zero]
  | m + 3 =>
    simp only [Nat.le_add_left 3 m, true_and, Nat.add_sub_cancel, Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [hermiteProbPoly_derivative (m + 2), Polynomial.derivative_C_mul, hermiteProbPoly_derivative (m + 1), Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      hermiteProbPoly_derivative m, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hermiteProbPoly_coeff_eq, hermiteProbCoeff]
    split_ifs with h; · rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
    · ring

/-- Exact universal order-`δ^1` identity: `g_1(d) = (1/2) H_d''' + (d - 1) H_d'` (`∀ d ≥ 1`). -/
theorem canonicalG1Poly_eq (d : ℕ) (hd : 1 ≤ d) :
    canonicalG1Poly d = Polynomial.C (1 / 2 : ℝ) * Polynomial.derivative^[3] (hermiteProbPoly d) +
      Polynomial.C ((d - 1 : ℕ) : ℝ) * Polynomial.derivative (hermiteProbPoly d) := by
  ext q; rw [canonicalG1Poly, coeff_deltaCoeffPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, coeff_deriv_hermite hd q, coeff_deriv3_hermite d q]
  by_cases h : q ≤ d ∧ q ≤ d + 1 ∧ (d + 1 - q) % 2 = 0
  · obtain ⟨hqd, hq1, hpar⟩ := h
    by_cases hqd1 : q ≤ d - 1
    · simp only [hqd, hq1, hpar, and_self, ↓reduceIte]; set i := (d + 1 - q) / 2
      have h2i : d + 1 - q = 2 * i := by have := Nat.div_add_mod (d + 1 - q) 2; rw [hpar, add_zero] at this; exact this.symm
      have hi1 : 1 ≤ i := by have := Nat.sub_add_cancel hq1; have := Nat.sub_add_cancel hd; linarith
      obtain ⟨r, hr⟩ : ∃ r, i = r + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
      rw [hr] at h2i ⊢
      have hdm : d - q = 2 * r + 1 := by have := Nat.sub_add_cancel hqd; have := Nat.sub_add_cancel hq1; linarith
      have hd1q : d - 1 - q = 2 * r := by have := Nat.sub_add_cancel hd; have := Nat.sub_add_cancel hqd; have := Nat.sub_add_cancel hqd1; linarith
      have hG := choose2ShiftProd_props (r + 1) q
      have hfr : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hfq : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hfdq : (Nat.factorial (2 * r + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
      have hsc_ne : (Nat.factorial (r + 1) : ℝ) * (2 : ℝ) ^ (r + 1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by positivity)
      have hfd := finDiff_poly_eval_deg_succ (choose2ShiftProd (r + 1) q) (2 * r + 1) (by rw [hG.2.1]; ring_nf; exact le_rfl)
      have hlead_r : (choose2ShiftProd (r + 1) q).coeff (2 * r + 1 + 1) = 1 := by
        have hdeg_r : 2 * r + 1 + 1 = (choose2ShiftProd (r + 1) q).natDegree := by rw [hG.2.1]; ring
        rw [hdeg_r]; exact hG.1.leadingCoeff
      rw [hlead_r,
          show (choose2ShiftProd (r + 1) q).coeff (2 * r + 1) = ((r + 1 : ℕ) : ℝ) * (2 * (q : ℝ) - 1) by
            simpa only [show 2 * (r + 1) - 1 = 2 * r + 1 by rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Nat.add_sub_cancel]] using hG.2.2.2 (Nat.succ_pos r), mul_one] at hfd
      have hlhs : (-1 : ℝ) ^ (r + 1) * ∑ k ∈ Finset.Icc q d, (d.choose k : ℝ) * (k.choose q : ℝ) * (-1 : ℝ) ^ (k - q) * 1 * (((k.choose 2).choose (r + 1) : ℕ) : ℝ) =
          (-1 : ℝ) ^ r * (Nat.factorial d : ℝ) * ((q : ℝ) + (r : ℝ)) / ((Nat.factorial r : ℝ) * (Nat.factorial q : ℝ) * (2 : ℝ) ^ r) := by
        rw [show (∑ k ∈ Finset.Icc q d, (d.choose k : ℝ) * (k.choose q : ℝ) * (-1 : ℝ) ^ (k - q) * 1 * (((k.choose 2).choose (r + 1) : ℕ) : ℝ)) =
            ∑ k ∈ Finset.Icc q d, (d.choose k : ℝ) * (k.choose q : ℝ) * (-1 : ℝ) ^ (k - q) * (((k.choose 2).choose (r + 1) : ℕ) : ℝ) by exact Finset.sum_congr rfl fun _ _ => by ring,
          reindex_Icc_to_finDiff d q hqd, Finset.sum_congr rfl fun j _ => by
            show _ = ((-1 : ℝ) ^ (2 * r + 1 - j) * ((2 * r + 1).choose j : ℝ) * (choose2ShiftProd (r + 1) q).eval (j : ℝ)) / ((Nat.factorial (r + 1) : ℝ) * (2 : ℝ) ^ (r + 1))
            rw [hG.2.2.1 j, hdm]; exact (eq_div_iff hsc_ne).mpr (by ring), ← Finset.sum_div, choose_eq_fact_div_real hqd, hdm, hfd,
          show (-1 : ℝ) ^ (2 * r + 1) = -1 by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul], Nat.factorial_succ r, pow_succ (2 : ℝ) r, pow_succ (-1 : ℝ) r]
        push_cast at hr1 ⊢; field_simp [hfr, hfq, hr1, h2r, hfdq]; ring
      rw [hlhs]; simp only [hqd1, show (d - 1 - q) % 2 = 0 by rw [hd1q, Nat.mul_mod_right], and_self, ↓reduceIte,
        show (d - 1 - q) / 2 = r by rw [hd1q, Nat.mul_div_cancel_left r (by norm_num)]]
      cases r with
      | zero =>
        have hno3 : ¬ (3 ≤ d ∧ q ≤ d - 3 ∧ (d - 3 - q) % 2 = 0) := fun ⟨h3, hq3, _⟩ => by
          have := Nat.sub_add_cancel h3; have := Nat.sub_add_cancel hd; have := Nat.sub_add_cancel hqd1; linarith
        simp only [hno3, ↓reduceIte, mul_zero, zero_add, Nat.cast_zero, add_zero]
        rw [show ((d - 1 : ℕ) : ℝ) = (q : ℝ) by have := Nat.sub_add_cancel hqd1; exact_mod_cast (show d - 1 = q by linarith)]; ring
      | succ s =>
        have h3 : 3 ≤ d := by have := Nat.sub_add_cancel hd; have := Nat.sub_add_cancel hqd1; linarith
        have hq3 : q ≤ d - 3 := by have := Nat.sub_add_cancel h3; have := Nat.sub_add_cancel hd; have := Nat.sub_add_cancel hqd1; linarith
        have hd3q : d - 3 - q = 2 * s := by have := Nat.sub_add_cancel h3; have := Nat.sub_add_cancel hd; have := Nat.sub_add_cancel hqd1; have := Nat.sub_add_cancel hq3; linarith
        simp only [h3, hq3, show (d - 3 - q) % 2 = 0 by rw [hd3q, Nat.mul_mod_right], and_self, ↓reduceIte,
          show (d - 3 - q) / 2 = s by rw [hd3q, Nat.mul_div_cancel_left s (by norm_num)]]
        have hd1_eq : ((d - 1 : ℕ) : ℝ) = (q : ℝ) + 2 * ((s + 1 : ℕ) : ℝ) := by have := Nat.sub_add_cancel hqd1; exact_mod_cast (show d - 1 = q + 2 * (s + 1) by linarith)
        have hfs : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        have hs1 : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
        rw [hd1_eq, Nat.factorial_succ s, pow_succ (2 : ℝ) s, pow_succ (-1 : ℝ) s]; push_cast at hs1 ⊢; field_simp [hfs, hfq, hs1, h2s]; ring
    · exfalso; have := Nat.sub_add_cancel hd; rw [show q = d by linarith, Nat.add_sub_cancel_left] at hpar; norm_num at hpar
  · simp only [h, ↓reduceIte]
    have hno1 : ¬ (q ≤ d - 1 ∧ (d - 1 - q) % 2 = 0) := fun ⟨hc1, hc2⟩ => h
      ⟨le_trans hc1 (Nat.sub_le d 1), le_trans hc1 (le_trans (Nat.sub_le d 1) (Nat.le_succ d)), by
        have := Nat.sub_add_cancel hd; have := Nat.sub_add_cancel hc1; have := Nat.sub_add_cancel (le_trans hc1 (le_trans (Nat.sub_le d 1) (Nat.le_succ d)))
        rw [show d + 1 - q = (d - 1 - q) + 2 by linarith, Nat.add_mod_right]; exact hc2⟩
    have hno3 : ¬ (3 ≤ d ∧ q ≤ d - 3 ∧ (d - 3 - q) % 2 = 0) := fun ⟨h3, hc1, hc2⟩ => h
      ⟨le_trans hc1 (Nat.sub_le d 3), le_trans hc1 (le_trans (Nat.sub_le d 3) (Nat.le_succ d)), by
        have := Nat.sub_add_cancel h3; have := Nat.sub_add_cancel hc1; have := Nat.sub_add_cancel (le_trans hc1 (le_trans (Nat.sub_le d 3) (Nat.le_succ d)))
        rw [show d + 1 - q = (d - 3 - q) + 2 * 2 by linarith, Nat.add_mul_mod_self_left]; exact hc2⟩
    simp only [hno1, hno3, ↓reduceIte, mul_zero, add_zero]

/-- Exact universal cubic correction identity: `d_{2,1}(d) = -(2/3) H_d'''` (`∀ d : ℕ`). -/
theorem canonicalD21Poly_eq (d : ℕ) :
    canonicalD21Poly d = Polynomial.C (-(2 / 3 : ℝ)) * Polynomial.derivative^[3] (hermiteProbPoly d) := by
  ext q; unfold canonicalD21Poly; rw [Polynomial.coeff_C_mul, coeff_deriv3_hermite d q]
  by_cases h3 : 3 ≤ d
  · simp only [h3, true_and, ↓reduceIte]; rw [coeff_deltaCoeffPoly]
    by_cases h : q ≤ d - 3 ∧ (d - 3 - q) % 2 = 0
    · obtain ⟨hq3, hpar⟩ := h; have hqd : q ≤ d := le_trans hq3 (Nat.sub_le d 3)
      simp only [hqd, hq3, hpar, and_self, ↓reduceIte]; set i := (d - 3 - q) / 2
      have h2i : d - 3 - q = 2 * i := by have := Nat.div_add_mod (d - 3 - q) 2; rw [hpar, add_zero] at this; exact this.symm
      have hdm : d - q = 2 * i + 3 := by have := Nat.sub_add_cancel h3; have := Nat.sub_add_cancel hqd; have := Nat.sub_add_cancel hq3; linarith
      set C3 : Polynomial ℝ := (Polynomial.X + Polynomial.C (q : ℝ)) * (Polynomial.X + Polynomial.C ((q : ℝ) - 1)) * (Polynomial.X + Polynomial.C ((q : ℝ) - 2))
      have hC3_mon : C3.Monic := ((Polynomial.monic_X_add_C _).mul (Polynomial.monic_X_add_C _)).mul (Polynomial.monic_X_add_C _)
      have hC3_deg : C3.natDegree = 3 := by
        have h12 : ((Polynomial.X + Polynomial.C (q : ℝ)) * (Polynomial.X + Polynomial.C ((q : ℝ) - 1))).Monic := (Polynomial.monic_X_add_C _).mul (Polynomial.monic_X_add_C _)
        rw [h12.natDegree_mul' (Polynomial.monic_X_add_C _).ne_zero, (Polynomial.monic_X_add_C _).natDegree_mul' (Polynomial.monic_X_add_C _).ne_zero,
          Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]
      have hG := choose2ShiftProd_props i q; set P : Polynomial ℝ := C3 * choose2ShiftProd i q
      have hP_deg : P.natDegree = 2 * i + 3 := by rw [hC3_mon.natDegree_mul' hG.1.ne_zero, hC3_deg, hG.2.1]; ring
      have hfi : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfq : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hfdq : (Nat.factorial (2 * i + 3) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2i_ne : (2 : ℝ) ^ i ≠ 0 := by positivity
      have hfd := (finDiff_poly_eval P (2 * i + 3)).2 (by rw [hP_deg])
      rw [show P.coeff (2 * i + 3) = 1 by rw [← hP_deg]; exact (hC3_mon.mul hG.1).leadingCoeff, mul_one] at hfd
      rw [show (∑ k ∈ Finset.Icc q d, (d.choose k : ℝ) * (k.choose q : ℝ) * (-1 : ℝ) ^ (k - q) * (4 * (k.choose 3 : ℝ)) * (((k.choose 2).choose i : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Icc q d, (d.choose k : ℝ) * (k.choose q : ℝ) * (-1 : ℝ) ^ (k - q) * (4 * (k.choose 3 : ℝ) * (((k.choose 2).choose i : ℕ) : ℝ)) by
            exact Finset.sum_congr rfl fun _ _ => by ring,
        reindex_Icc_to_finDiff d q hqd, Finset.sum_congr rfl fun j _ => by
          show _ = (2 * ((-1 : ℝ) ^ (2 * i + 3 - j) * ((2 * i + 3).choose j : ℝ) * P.eval (j : ℝ))) / (3 * (Nat.factorial i : ℝ) * (2 : ℝ) ^ i)
          have hPev : P.eval (j : ℝ) = (6 * ((q + j).choose 3 : ℝ)) * ((Nat.factorial i : ℝ) * (2 : ℝ) ^ i * ((((q + j).choose 2).choose i : ℕ) : ℝ)) := by
            dsimp only [P, C3]; rw [Polynomial.eval_mul, hG.2.2.1 j]; simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
            have h6 := six_mul_choose_three_real (q + j); push_cast at h6
            rw [show ((j : ℝ) + (q : ℝ)) * ((j : ℝ) + ((q : ℝ) - 1)) * ((j : ℝ) + ((q : ℝ) - 2)) =
              ((q : ℝ) + (j : ℝ)) * (((q : ℝ) + (j : ℝ)) - 1) * (((q : ℝ) + (j : ℝ)) - 2) by ring, ← h6]
          rw [hPev, hdm]; exact (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hfi) h2i_ne)).mpr (by ring),
        ← Finset.sum_div, ← Finset.mul_sum, choose_eq_fact_div_real hqd, hdm, hfd,
        show (-1 : ℝ) ^ (2 * i + 3) = -1 by rw [show 2 * i + 3 = 2 * (i + 1) + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]]
      field_simp [hfi, hfq, h2i_ne, hfdq]
    · simp only [h, and_false, ↓reduceIte, mul_zero]
  · simp only [h3, false_and, ↓reduceIte, Polynomial.coeff_zero, mul_zero]

/-- **Master Canonical `δ_1`-Cancellation Polynomial Identity (`∀ d ≥ 1`, incl. `d = 5..10`):**
    `g_1(d) + (1/4) d_{2,1}(d) = (1/3) H_d''' + (d - 1) H_d'` (`1/2 - 1/6 = 1/3`, `2.25×` `N_0` tightening). -/
theorem canonical_delta1_cancellation (d : ℕ) (hd : 1 ≤ d) :
    canonicalG1Poly d + Polynomial.C (1 / 4 : ℝ) * canonicalD21Poly d =
      Polynomial.C (1 / 3 : ℝ) * Polynomial.derivative^[3] (hermiteProbPoly d) +
        Polynomial.C ((d - 1 : ℕ) : ℝ) * Polynomial.derivative (hermiteProbPoly d) := by
  rw [canonicalG1Poly_eq d hd, canonicalD21Poly_eq d, ← mul_assoc, ← map_mul]
  have hc : Polynomial.C (1 / 2 : ℝ) + Polynomial.C ((1 / 4 : ℝ) * -(2 / 3 : ℝ)) = Polynomial.C (1 / 3 : ℝ) := by
    rw [← map_add]; congr 1; norm_num
  calc Polynomial.C (1 / 2 : ℝ) * Polynomial.derivative^[3] (hermiteProbPoly d) + Polynomial.C ((d - 1 : ℕ) : ℝ) * Polynomial.derivative (hermiteProbPoly d) +
        Polynomial.C ((1 / 4 : ℝ) * -(2 / 3 : ℝ)) * Polynomial.derivative^[3] (hermiteProbPoly d)
      = (Polynomial.C (1 / 2 : ℝ) + Polynomial.C ((1 / 4 : ℝ) * -(2 / 3 : ℝ))) * Polynomial.derivative^[3] (hermiteProbPoly d) +
        Polynomial.C ((d - 1 : ℕ) : ℝ) * Polynomial.derivative (hermiteProbPoly d) := by ring
    _ = _ := by rw [hc]

-- ============================================================================
-- SECTION 3: BINOMIAL EXPANSION, ORDER-3 TAYLOR REMAINDER & LOG-SPACE CONVEXITY
-- ============================================================================

theorem exp_two_mul_nat_eq_binom_expm1 (k : ℕ) (t : ℝ) :
    Real.exp (2 * (k : ℝ) * t) = ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (Real.exp (2 * t) - 1) ^ r := by
  conv_lhs => rw [show 2 * (k : ℝ) * t = (k : ℝ) * (2 * t) by ring, Real.exp_natCast_mul,
    show Real.exp (2 * t) = (Real.exp (2 * t) - 1) + 1 by ring, add_pow]
  exact Finset.sum_congr rfl fun r _ => by rw [one_pow, mul_one, mul_comm]

theorem abs_expm1_two_mul_le_of_nonpos {t : ℝ} (ht : t ≤ 0) : |Real.exp (2 * t) - 1| ≤ 2 * |t| := by
  have he1 : Real.exp (2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : 2 * t + 1 ≤ Real.exp (2 * t) := Real.add_one_le_exp (2 * t)
  rw [abs_of_nonpos (by linarith), abs_of_nonpos ht]; linarith

theorem expm1_two_mul_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.exp (2 * t) - 1 ∧ Real.exp (2 * t) - 1 ≤ 2 * t * Real.exp (2 * t) := by
  refine ⟨by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * t)], ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * t)) (Real.exp_pos (2 * t)).le
  rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero] at hmul; linarith

theorem exp_neg_taylor3_rem_abs_le (r : ℝ) :
    |Real.exp (-r) - (1 - r + r ^ 2 / 2)| ≤ (|r| ^ 3 / 6) * max 1 (Real.exp (-r)) := by
  have h := exp_taylor_rem_abs_le 2 (-r)
  have hsum : ∑ k ∈ Finset.range 3, (-r) ^ k / (Nat.factorial k : ℝ) = 1 - r + r ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial]; norm_num; ring
  have hmax : Real.exp (max (-r) 0) = max 1 (Real.exp (-r)) := by
    rcases le_or_gt (-r) 0 with hle | hgt
    · rw [max_eq_right hle, Real.exp_zero, max_eq_left (Real.exp_le_one_iff.mpr hle)]
    · rw [max_eq_left hgt.le, max_eq_right (Real.one_le_exp hgt.le)]
  rw [hsum, abs_neg, hmax, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at h; linarith

noncomputable def logSpacePotential (L : ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ := -(2 * (n : ℝ) + 1) * y - L (Real.exp y)
noncomputable def logSpacePotentialDeriv (L : ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ := -(2 * (n : ℝ) + 1) - Real.exp y * deriv L (Real.exp y)
noncomputable def logSpacePotentialDeriv2 (L : ℝ → ℝ) (y : ℝ) : ℝ :=
  -Real.exp y * deriv L (Real.exp y) - (Real.exp y) ^ 2 * iteratedDeriv 2 L (Real.exp y)

/-- **Global Log-Space Strict Convexity (`∀ n : ℕ, ∀ y : ℝ`):** `V_n''(y) = -u L'(u) - u^2 L''(u) > 0`. -/
theorem logSpacePotential_derivs_and_strictConvex {L : ℝ → ℝ} (n : ℕ)
    (hd1 : ∀ u : ℝ, 0 < u → HasDerivAt L (deriv L u) u) (hd2 : ∀ u : ℝ, 0 < u → HasDerivAt (deriv L) (iteratedDeriv 2 L u) u)
    (hL1_np : ∀ u : ℝ, 0 < u → deriv L u ≤ 0) (hL2_neg : ∀ u : ℝ, 0 < u → iteratedDeriv 2 L u < 0) :
    (∀ y : ℝ, HasDerivAt (logSpacePotential L n) (logSpacePotentialDeriv L n y) y) ∧
    (∀ y : ℝ, HasDerivAt (logSpacePotentialDeriv L n) (logSpacePotentialDeriv2 L y) y) ∧
    (∀ y : ℝ, 0 < logSpacePotentialDeriv2 L y) ∧ StrictMono (logSpacePotentialDeriv L n) ∧
    (∀ y₁ y₂ : ℝ, logSpacePotentialDeriv L n y₁ = 0 → logSpacePotentialDeriv L n y₂ = 0 → y₁ = y₂) := by
  have hV1 : ∀ y : ℝ, HasDerivAt (logSpacePotential L n) (logSpacePotentialDeriv L n y) y := fun y =>
    (((hasDerivAt_id y).const_mul (-(2 * (n : ℝ) + 1))).sub
      ((hd1 (Real.exp y) (Real.exp_pos y)).comp y (Real.hasDerivAt_exp y))).congr_deriv (by dsimp only [logSpacePotentialDeriv]; ring)
  have hV2 : ∀ y : ℝ, HasDerivAt (logSpacePotentialDeriv L n) (logSpacePotentialDeriv2 L y) y := fun y =>
    (((Real.hasDerivAt_exp y).mul ((hd2 (Real.exp y) (Real.exp_pos y)).comp y (Real.hasDerivAt_exp y))).const_sub
      (-(2 * (n : ℝ) + 1))).congr_deriv (by dsimp only [logSpacePotentialDeriv2, Function.comp_apply]; ring)
  have hpos : ∀ y : ℝ, 0 < logSpacePotentialDeriv2 L y := fun y => by
    dsimp only [logSpacePotentialDeriv2]; have hu := Real.exp_pos y; have hsq := sq_pos_of_pos hu
    nlinarith [hL1_np (Real.exp y) hu, hL2_neg (Real.exp y) hu]
  have hmono : StrictMono (logSpacePotentialDeriv L n) := fun a b hab =>
    (strictMonoOn_of_deriv_pos convex_univ (continuous_iff_continuousAt.mpr fun y => (hV2 y).continuousAt).continuousOn
      fun y _ => by rw [(hV2 y).deriv]; exact hpos y) (Set.mem_univ a) (Set.mem_univ b) hab
  exact ⟨hV1, hV2, hpos, hmono, fun y₁ y₂ h1 h2 => hmono.injective (h1.trans h2.symm)⟩

-- ============================================================================
-- SECTION 4: AIRTIGHT PURE-INTEGER IVT COEFFICIENT-BOX ENGINE (`T2-AUDIT-01`)
-- ============================================================================

def intLtBool (a b : ℤ) : Bool := match b - a with | Int.ofNat (_ + 1) => true | _ => false

theorem intLtBool_sound {a b : ℤ} (h : intLtBool a b = true) : a < b := by
  unfold intLtBool at h; cases hsub : b - a with
  | ofNat k =>
    cases k with
    | zero => simp [hsub] at h
    | succ n =>
      have hpos : (0 : ℤ) < b - a := by rw [hsub, Int.ofNat_eq_natCast]; exact Int.natCast_pos.mpr (Nat.succ_pos n)
      linarith
  | negSucc _ => simp [hsub] at h

/-- Pure-integer worst-case interval bounds for `S * Q^d * ∑_{k=0}^{m-1} c_k (p / Q)^k`. -/
def polyBoxEvalAuxZ (d : ℕ) (lo hi : ℕ → ℤ) (p : ℤ) (Q : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | m + 1 => let prev := polyBoxEvalAuxZ d lo hi p Q m; let w : ℤ := p ^ m * (Q : ℤ) ^ (d - m)
    match w with | Int.ofNat _ => (prev.1 + lo m * w, prev.2 + hi m * w) | Int.negSucc _ => (prev.1 + hi m * w, prev.2 + lo m * w)

theorem polyBoxEvalAuxZ_sound {P : Polynomial ℝ} {d S Q : ℕ} {lo hi : ℕ → ℤ} {p : ℤ} (hS : 0 < S) (hQ : 0 < Q)
    (hcoeff : ∀ k ≤ d, (lo k : ℝ) / (S : ℝ) ≤ P.coeff k ∧ P.coeff k ≤ (hi k : ℝ) / (S : ℝ)) :
    ∀ m ≤ d + 1, let b := polyBoxEvalAuxZ d lo hi p Q m
      (b.1 : ℝ) ≤ (S : ℝ) * (Q : ℝ) ^ d * ∑ k ∈ Finset.range m, P.coeff k * ((p : ℝ) / (Q : ℝ)) ^ k ∧
      (S : ℝ) * (Q : ℝ) ^ d * ∑ k ∈ Finset.range m, P.coeff k * ((p : ℝ) / (Q : ℝ)) ^ k ≤ (b.2 : ℝ)
  | 0, _ => by simp [polyBoxEvalAuxZ]
  | m + 1, hm => by
    have ih := polyBoxEvalAuxZ_sound (P := P) (lo := lo) (hi := hi) (p := p) hS hQ hcoeff m (Nat.le_of_succ_le hm)
    have hmd : m ≤ d := Nat.lt_succ_iff.mp hm
    have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS; have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hlo : (lo m : ℝ) ≤ (S : ℝ) * P.coeff m := by have := (div_le_iff₀ hSR).mp (hcoeff m hmd).1; linarith
    have hhi : (S : ℝ) * P.coeff m ≤ (hi m : ℝ) := by have := (le_div_iff₀ hSR).mp (hcoeff m hmd).2; linarith
    have hterm : (S : ℝ) * (Q : ℝ) ^ d * (P.coeff m * ((p : ℝ) / (Q : ℝ)) ^ m) =
        ((S : ℝ) * P.coeff m) * (((p ^ m * (Q : ℤ) ^ (d - m) : ℤ) : ℝ)) := by
      rw [show (Q : ℝ) ^ d = (Q : ℝ) ^ m * (Q : ℝ) ^ (d - m) by rw [← pow_add, Nat.add_sub_of_le hmd], div_pow]
      push_cast; field_simp [(pow_pos hQR m).ne']
    dsimp only at ih ⊢; unfold polyBoxEvalAuxZ; dsimp only; rw [Finset.sum_range_succ, mul_add, hterm]
    cases hw : (p ^ m * (Q : ℤ) ^ (d - m)) with
    | ofNat n =>
      have hw_nn : (0 : ℝ) ≤ ((Int.ofNat n : ℤ) : ℝ) := by rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact Nat.cast_nonneg n
      have h1 := mul_le_mul_of_nonneg_right hlo hw_nn; have h2 := mul_le_mul_of_nonneg_right hhi hw_nn
      constructor <;> (dsimp only; rw [Int.cast_add, Int.cast_mul]; linarith [ih.1, ih.2])
    | negSucc n =>
      have hw_np : ((Int.negSucc n : ℤ) : ℝ) ≤ 0 := (Int.cast_lt_zero.mpr (Int.negSucc_lt_zero n)).le
      have h1 := mul_le_mul_of_nonpos_right hhi hw_np; have h2 := mul_le_mul_of_nonpos_right hlo hw_np
      constructor <;> (dsimp only; rw [Int.cast_add, Int.cast_mul]; linarith [ih.1, ih.2])

/-- **`T2-AUDIT-01` Airtight Universal Pure-Integer IVT Coefficient-Box Hyperbolicity Theorem.** -/
theorem isHyperbolicRealPoly_of_intBox_ivt {P : Polynomial ℝ} {d S Q : ℕ} {lo hi p : ℕ → ℤ}
    (hS : 0 < S) (hQ : 0 < Q) (hdeg : P.natDegree ≤ d)
    (hcoeff : ∀ k ≤ d, (lo k : ℝ) / (S : ℝ) ≤ P.coeff k ∧ P.coeff k ≤ (hi k : ℝ) / (S : ℝ))
    (hlead : 0 < lo d ∨ hi d < 0) (hp_inc : ∀ i < d, p i < p (i + 1))
    (hsign : ∀ j ≤ d, ((d - j) % 2 = 0 → 0 < (polyBoxEvalAuxZ d lo hi (p j) Q (d + 1)).1) ∧
      ((d - j) % 2 ≠ 0 → (polyBoxEvalAuxZ d lo hi (p j) Q (d + 1)).2 < 0)) : IsHyperbolicRealPoly P := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS; have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hcd_ne : P.coeff d ≠ 0 := by
    have hd := hcoeff d le_rfl; rcases hlead with hp | hn
    · linarith [div_pos (Int.cast_pos.mpr hp) hSR]
    · linarith [div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hn) hSR]
  have hscale_pos : (0 : ℝ) < (S : ℝ) * (Q : ℝ) ^ d := mul_pos hSR (pow_pos hQR d)
  refine isHyperbolicRealPoly_of_strict_sign_alternation (fun h0 => hcd_ne (by rw [h0, Polynomial.coeff_zero]))
    (le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hcd_ne))
    (fun j => (p j : ℝ) / (Q : ℝ)) (fun i hi => div_lt_div_of_pos_right (Int.cast_lt.mpr (hp_inc i hi)) hQR) fun j hj => ?_
  have hbox := polyBoxEvalAuxZ_sound (P := P) (lo := lo) (hi := hi) (p := p j) hS hQ hcoeff (d + 1) le_rfl
  dsimp only at hbox; rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) ((p j : ℝ) / (Q : ℝ))] at hbox
  exact ⟨fun hev => by have : (0 : ℝ) < ((polyBoxEvalAuxZ d lo hi (p j) Q (d + 1)).1 : ℝ) := Int.cast_pos.mpr ((hsign j hj).1 hev); nlinarith [hbox.1],
    fun hodd => by have : ((polyBoxEvalAuxZ d lo hi (p j) Q (d + 1)).2 : ℝ) < 0 := Int.cast_lt_zero.mpr ((hsign j hj).2 hodd); nlinarith [hbox.2]⟩

def checkNodesStrictIncZ : List ℤ → Bool
  | [] => true | [_] => true | a :: b :: rest => intLtBool a b && checkNodesStrictIncZ (b :: rest)

def checkPolyBoxNodeZ (d j : ℕ) (lo hi : ℕ → ℤ) (p : ℤ) (Q : ℕ) : Bool :=
  let b := polyBoxEvalAuxZ d lo hi p Q (d + 1); if (d - j) % 2 == 0 then intLtBool 0 b.1 else intLtBool b.2 0

def checkAllPolyBoxNodesZ (d : ℕ) (lo hi : ℕ → ℤ) (Q : ℕ) : List ℤ → ℕ → Bool
  | [], _ => true | p :: rest, j => checkPolyBoxNodeZ d j lo hi p Q && checkAllPolyBoxNodesZ d lo hi Q rest (j + 1)

def checkPolyBoxIVTFn (d : ℕ) (lo hi : ℕ → ℤ) (pNodes : List ℤ) (Q : ℕ) : Bool :=
  Nat.ble 1 d && Nat.blt 0 Q && (pNodes.length == d + 1) && (intLtBool 0 (lo d) || intLtBool (hi d) 0) &&
    checkNodesStrictIncZ pNodes && checkAllPolyBoxNodesZ d lo hi Q pNodes 0

def checkPolyBoxIVT (d : ℕ) (coeffs : List (ℤ × ℤ)) (pNodes : List ℤ) (Q : ℕ) : Bool :=
  (coeffs.length == d + 1) && checkPolyBoxIVTFn d (fun k => (coeffs.getD k (0, 0)).1) (fun k => (coeffs.getD k (0, 0)).2) pNodes Q

private theorem bool_or_split {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with | true => exact Or.inl rfl | false => exact Or.inr (by simpa using h)

private theorem checkNodesStrictIncZ_sound :
    ∀ (xs : List ℤ), checkNodesStrictIncZ xs = true → ∀ i, i + 1 < xs.length → xs.getD i 0 < xs.getD (i + 1) 0
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | [_], _, _, hi => by simp at hi
  | _ :: b :: rest, h, i, hi => by
    obtain ⟨hlt, hrec⟩ := Bool.and_eq_true_iff.mp h; cases i with
    | zero => simpa only [List.getD_cons_zero, List.getD_cons_succ] using intLtBool_sound hlt
    | succ i' => simpa only [List.getD_cons_succ] using checkNodesStrictIncZ_sound (b :: rest) hrec i' (Nat.lt_of_succ_lt_succ hi)

private theorem checkAllPolyBoxNodesZ_sound (d : ℕ) (lo hi : ℕ → ℤ) (Q : ℕ) :
    ∀ (xs : List ℤ) (j0 : ℕ), checkAllPolyBoxNodesZ d lo hi Q xs j0 = true →
      ∀ i, i < xs.length → checkPolyBoxNodeZ d (j0 + i) lo hi (xs.getD i 0) Q = true
  | [], _, _, _, hidx => absurd hidx (Nat.not_lt_zero _)
  | _ :: rest, j0, h, i, hidx => by
    obtain ⟨h0, hrec⟩ := Bool.and_eq_true_iff.mp h; cases i with
    | zero => simpa only [Nat.add_zero, List.getD_cons_zero] using h0
    | succ i' => simpa only [List.getD_cons_succ, show j0 + 1 + i' = j0 + (i' + 1) by ring] using
        checkAllPolyBoxNodesZ_sound d lo hi Q rest (j0 + 1) hrec i' (Nat.lt_of_succ_lt_succ hidx)

theorem isHyperbolicRealPoly_of_checkPolyBoxIVTFn {P : Polynomial ℝ} {d S Q : ℕ} {lo hi : ℕ → ℤ}
    {pNodes : List ℤ} (hS : 0 < S) (hdeg : P.natDegree ≤ d)
    (hcoeff : ∀ k ≤ d, (lo k : ℝ) / (S : ℝ) ≤ P.coeff k ∧ P.coeff k ≤ (hi k : ℝ) / (S : ℝ))
    (hchk : checkPolyBoxIVTFn d lo hi pNodes Q = true) : IsHyperbolicRealPoly P := by
  unfold checkPolyBoxIVTFn at hchk
  obtain ⟨hchk, hall_b⟩ := Bool.and_eq_true_iff.mp hchk; obtain ⟨hchk, hinc_b⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hchk, hlead_b⟩ := Bool.and_eq_true_iff.mp hchk; obtain ⟨hchk, hlen_b⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨_, hQ_b⟩ := Bool.and_eq_true_iff.mp hchk; have hlen : pNodes.length = d + 1 := eq_of_beq hlen_b
  refine isHyperbolicRealPoly_of_intBox_ivt (p := fun j => pNodes.getD j 0) hS (Nat.le_of_ble_eq_true hQ_b)
    hdeg hcoeff ((bool_or_split hlead_b).imp intLtBool_sound intLtBool_sound)
    (fun i hi => checkNodesStrictIncZ_sound pNodes hinc_b i (by rw [hlen]; exact Nat.succ_lt_succ hi)) fun j hj => ?_
  have hnd := checkAllPolyBoxNodesZ_sound d lo hi Q pNodes 0 hall_b j (by rw [hlen]; exact Nat.lt_succ_of_le hj)
  rw [Nat.zero_add] at hnd; unfold checkPolyBoxNodeZ at hnd
  exact ⟨fun hev => by simp only [hev, beq_self_eq_true, ↓reduceIte] at hnd; exact intLtBool_sound hnd,
    fun hodd => by simp only [beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte] at hnd; exact intLtBool_sound hnd⟩

theorem isHyperbolicRealPoly_of_checkPolyBoxIVT {P : Polynomial ℝ} {d S Q : ℕ} {coeffs : List (ℤ × ℤ)}
    {pNodes : List ℤ} (hS : 0 < S) (hdeg : P.natDegree ≤ d)
    (hcoeff : ∀ k ≤ d, ((coeffs.getD k (0, 0)).1 : ℝ) / (S : ℝ) ≤ P.coeff k ∧ P.coeff k ≤ ((coeffs.getD k (0, 0)).2 : ℝ) / (S : ℝ))
    (hchk : checkPolyBoxIVT d coeffs pNodes Q = true) : IsHyperbolicRealPoly P :=
  isHyperbolicRealPoly_of_checkPolyBoxIVTFn hS hdeg hcoeff (Bool.and_eq_true_iff.mp hchk).2

/-- **General Symbolic Box-to-Hyperbolicity Transfer** (`InBox`, finite `[N_lo, N_hi]`, and infinite `[N_inf, ∞)`). -/
theorem isHyperbolicRealPoly_of_box_family_transfer {P_fam : ℕ → Polynomial ℝ} {InBox : ℕ → Prop}
    {d S Q : ℕ} {coeffs : List (ℤ × ℤ)} {pNodes : List ℤ} (hS : 0 < S) (hdeg : ∀ n, InBox n → (P_fam n).natDegree ≤ d)
    (hcoeff : ∀ n, InBox n → ∀ k ≤ d, ((coeffs.getD k (0, 0)).1 : ℝ) / (S : ℝ) ≤ (P_fam n).coeff k ∧ (P_fam n).coeff k ≤ ((coeffs.getD k (0, 0)).2 : ℝ) / (S : ℝ))
    (hchk : checkPolyBoxIVT d coeffs pNodes Q = true) : ∀ n, InBox n → IsHyperbolicRealPoly (P_fam n) :=
  fun n hn => isHyperbolicRealPoly_of_checkPolyBoxIVT hS (hdeg n hn) (hcoeff n hn) hchk

theorem isHyperbolicRealPoly_of_finiteBox_transfer {P_fam : ℕ → Polynomial ℝ} {N_lo N_hi d S Q : ℕ} {coeffs : List (ℤ × ℤ)} {pNodes : List ℤ}
    (hS : 0 < S) (hdeg : ∀ n, N_lo ≤ n → n ≤ N_hi → (P_fam n).natDegree ≤ d)
    (hcoeff : ∀ n, N_lo ≤ n → n ≤ N_hi → ∀ k ≤ d, ((coeffs.getD k (0, 0)).1 : ℝ) / (S : ℝ) ≤ (P_fam n).coeff k ∧ (P_fam n).coeff k ≤ ((coeffs.getD k (0, 0)).2 : ℝ) / (S : ℝ))
    (hchk : checkPolyBoxIVT d coeffs pNodes Q = true) : ∀ n, N_lo ≤ n → n ≤ N_hi → IsHyperbolicRealPoly (P_fam n) :=
  fun n h1 h2 => isHyperbolicRealPoly_of_box_family_transfer (InBox := fun m => N_lo ≤ m ∧ m ≤ N_hi) hS (fun m hm => hdeg m hm.1 hm.2) (fun m hm => hcoeff m hm.1 hm.2) hchk n ⟨h1, h2⟩

theorem isHyperbolicRealPoly_of_infBox_transfer {P_fam : ℕ → Polynomial ℝ} {N_inf d S Q : ℕ} {coeffs : List (ℤ × ℤ)} {pNodes : List ℤ}
    (hS : 0 < S) (hdeg : ∀ n, N_inf ≤ n → (P_fam n).natDegree ≤ d)
    (hcoeff : ∀ n, N_inf ≤ n → ∀ k ≤ d, ((coeffs.getD k (0, 0)).1 : ℝ) / (S : ℝ) ≤ (P_fam n).coeff k ∧ (P_fam n).coeff k ≤ ((coeffs.getD k (0, 0)).2 : ℝ) / (S : ℝ))
    (hchk : checkPolyBoxIVT d coeffs pNodes Q = true) : ∀ n, N_inf ≤ n → IsHyperbolicRealPoly (P_fam n) :=
  isHyperbolicRealPoly_of_box_family_transfer (InBox := fun m => N_inf ≤ m) hS hdeg hcoeff hchk

theorem isHyperbolicRealPoly_C_mul_iff {c : ℝ} {P : Polynomial ℝ} (hc : c ≠ 0) :
    IsHyperbolicRealPoly (Polynomial.C c * P) ↔ IsHyperbolicRealPoly P :=
  ⟨fun hP z hz => hP z (by rw [map_mul, Polynomial.aeval_C, hz, mul_zero]),
   fun hP z hz => hP z ((mul_eq_zero.mp (by simpa only [map_mul, Polynomial.aeval_C, Complex.coe_algebraMap] using hz)).resolve_left (Complex.ofReal_ne_zero.mpr hc))⟩

theorem isHyperbolicRealPoly_of_C_mul_pos {c : ℝ} {P : Polynomial ℝ} (hc : 0 < c)
    (hP : IsHyperbolicRealPoly (Polynomial.C c * P)) : IsHyperbolicRealPoly P :=
  (isHyperbolicRealPoly_C_mul_iff hc.ne').mp hP

def jensenMomentWeight (d n k : ℕ) : ℕ :=
  d.choose k * Nat.factorial (n + k) * (Nat.factorial (2 * (n + d)) / Nat.factorial (2 * (n + k)))

/-- **Reusable Finite-Prefix Dyadic Moment-Box IVT Verifier (`∀ d ≥ 1, ∀ n : ℕ`):**
    Certifies `IsHyperbolicRealPoly (jensenPoly γ d n)` from rational moment brackets and dyadic `Q = 2^q_shift`. -/
theorem jensenPoly_hyperbolic_of_momentBox_dyadicIVT {γ M : ℕ → ℝ} {d n S q_shift : ℕ} {moms : List (ℤ × ℤ)} {pNodes : List ℤ}
    (hS : 0 < S) (hγ : ∀ k ≤ d, γ (n + k) = ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) * M (n + k))
    (hmoms : ∀ k ≤ d, ((moms.getD k (0, 0)).1 : ℝ) / (S : ℝ) ≤ M (n + k) ∧ M (n + k) ≤ ((moms.getD k (0, 0)).2 : ℝ) / (S : ℝ))
    (hchk : checkPolyBoxIVTFn d (fun k => (jensenMomentWeight d n k : ℤ) * (moms.getD k (0, 0)).1)
      (fun k => (jensenMomentWeight d n k : ℤ) * (moms.getD k (0, 0)).2) pNodes (2 ^ q_shift) = true) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  set c : ℝ := (Nat.factorial (2 * (n + d)) : ℝ); have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set P : Polynomial ℝ := Polynomial.C c * jensenPoly γ d n
  have hP_deg : P.natDegree ≤ d := (Polynomial.natDegree_C_mul_le c _).trans
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      unfold jensenPoly; change Polynomial.lcoeff ℝ m _ = 0; rw [map_sum]
      exact Finset.sum_eq_zero fun j hj => by
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : m ≠ j := by intro heq; subst heq; exact not_le_of_gt hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        simp only [hne, ↓reduceIte, mul_zero])
  have hbox : ∀ k ≤ d, (((jensenMomentWeight d n k : ℤ) * (moms.getD k (0, 0)).1 : ℤ) : ℝ) / (S : ℝ) ≤ P.coeff k ∧
      P.coeff k ≤ (((jensenMomentWeight d n k : ℤ) * (moms.getD k (0, 0)).2 : ℤ) : ℝ) / (S : ℝ) := fun k hk => by
    have hP_coeff : P.coeff k = (jensenMomentWeight d n k : ℝ) * M (n + k) := by
      dsimp only [P]; rw [Polynomial.coeff_C_mul]
      have hJc : (jensenPoly γ d n).coeff k = (d.choose k : ℝ) * γ (n + k) := by
        unfold jensenPoly; change Polynomial.lcoeff ℝ k _ = _; rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single k (fun b _ hbk => by simp only [Ne.symm hbk, ↓reduceIte])
          (fun hmem => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem)]; simp
      have hfac_eq : ((Nat.factorial (2 * (n + d)) / Nat.factorial (2 * (n + k)) : ℕ) : ℝ) * (Nat.factorial (2 * (n + k)) : ℝ) = c := by
        dsimp only [c]; exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by linarith))
      rw [hJc, hγ k hk]; unfold jensenMomentWeight; push_cast
      rw [← hfac_eq]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (n + k)))]
    rw [hP_coeff]; have hw_nn : (0 : ℝ) ≤ (jensenMomentWeight d n k : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left (hmoms k hk).1 hw_nn; have h2 := mul_le_mul_of_nonneg_left (hmoms k hk).2 hw_nn
    push_cast; rw [mul_div_assoc, mul_div_assoc]; exact ⟨h1, h2⟩
  exact isHyperbolicRealPoly_of_C_mul_pos hc_pos (isHyperbolicRealPoly_of_checkPolyBoxIVTFn hS hP_deg hbox hchk)

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
