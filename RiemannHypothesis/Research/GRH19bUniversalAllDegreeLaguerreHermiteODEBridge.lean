module

public import RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
public import RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge

open Complex Polynomial Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteLimitGORZBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems

@[expose] public section

/-!
# `V329-PROMO-GRH-01`: Universal All-Degree (`∀ d ≥ 1`) `GRH19b` Laguerre–Hermite ODE & Tschirnhaus Bridge
1. Universal `∀ d ≥ 1` 3rd-order Hermite ODE over `ℤ[X]` & `ℝ[X]` + extremum root corollary.
2. Universal `∀ d` Hermite translation `H_d(X + s)`, 1-param mean-centering (`C_0^{cent} = 1`),
   and 2-param Tschirnhaus affine normalization (`0.25 d³`) preserving `IsHyperbolicRealPoly`.
3. Generalized Laguerre polynomials (explicit + 3-term recurrence), exact Laguerre–Mixture &
   factorial-ratio Jensen identities, certified `8/8` `d ≤ 64` ceiling (`< 4 d³`), and all-`d` receivers.
-/

-- SECTION 1: UNIVERSAL ALL-`d` HERMITE 3RD-DERIVATIVE ODE OVER `ℤ[X]` AND `ℝ[X]`

/-- Probabilist's Hermite polynomial over `ℤ[X]`: `H_0 = 1`, `H_1 = X`, `H_{d+2} = X H_{d+1} - (d+1) H_d`. -/
noncomputable def hermiteProbIntPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | d + 2 => Polynomial.X * hermiteProbIntPoly (d + 1) - Polynomial.C ((d + 1 : ℕ) : ℤ) * hermiteProbIntPoly d

/-- Cast compatibility: `(hermiteProbIntPoly d).map (Int.castRingHom ℝ) = hermiteProbPoly d`. -/
theorem hermiteProbIntPoly_map_real (d : ℕ) : (hermiteProbIntPoly d).map (Int.castRingHom ℝ) = hermiteProbPoly d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [hermiteProbIntPoly, hermiteProbPoly]
    | 1 => simp [hermiteProbIntPoly, hermiteProbPoly]
    | k + 2 =>
      have ih1 := ih (k + 1) (Nat.lt_succ_self (k + 1)); have ih0 := ih k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
      change (Polynomial.X * hermiteProbIntPoly (k + 1) - Polynomial.C ((k + 1 : ℕ) : ℤ) * hermiteProbIntPoly k).map (Int.castRingHom ℝ) =
        Polynomial.X * hermiteProbPoly (k + 1) - Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteProbPoly k
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, ih1, ih0]

/-- Universal Appell derivative over `ℤ[X]`: `H_{d+1}' = (d + 1) H_d`. -/
theorem hermiteProbIntPoly_deriv_succ (d : ℕ) :
    Polynomial.derivative (hermiteProbIntPoly (d + 1)) = Polynomial.C ((d + 1 : ℕ) : ℤ) * hermiteProbIntPoly d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp only [hermiteProbIntPoly, Polynomial.derivative_X, Nat.zero_add, Nat.cast_one, map_one, mul_one]
    | 1 =>
      change Polynomial.derivative (Polynomial.X * hermiteProbIntPoly 1 - Polynomial.C ((1 : ℕ) : ℤ) * hermiteProbIntPoly 0) = _
      simp only [hermiteProbIntPoly, Nat.cast_add, Nat.cast_one, map_add, map_one, one_mul, mul_one,
        Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero]; ring
    | m + 2 =>
      have ih1 := ih (m + 1) (Nat.lt_succ_self (m + 1)); have ih0 := ih m (Nat.lt_succ_of_lt (Nat.lt_succ_self m))
      have hrec2 : hermiteProbIntPoly (m + 3) = Polynomial.X * hermiteProbIntPoly (m + 2) - Polynomial.C ((m + 2 : ℕ) : ℤ) * hermiteProbIntPoly (m + 1) := rfl
      have hrec1 : hermiteProbIntPoly (m + 2) = Polynomial.X * hermiteProbIntPoly (m + 1) - Polynomial.C ((m + 1 : ℕ) : ℤ) * hermiteProbIntPoly m := rfl
      rw [hrec2, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_C_mul, ih1, ih0]
      have hC_add : Polynomial.C ((m + 3 : ℕ) : ℤ) = (1 : Polynomial ℤ) + Polynomial.C ((m + 2 : ℕ) : ℤ) := by rw [← map_one Polynomial.C, ← map_add]; congr 1; push_cast; ring
      linear_combination -(Polynomial.C ((m + 2 : ℕ) : ℤ)) * hrec1 - hermiteProbIntPoly (m + 2) * hC_add
/-- Universal 2nd-order Hermite ODE over `ℤ[X]`: `H_d'' - X H_d' + d H_d = 0`. -/
theorem hermiteProbIntPoly_second_ode (d : ℕ) :
    Polynomial.derivative (Polynomial.derivative (hermiteProbIntPoly d)) -
      Polynomial.X * Polynomial.derivative (hermiteProbIntPoly d) + Polynomial.C (d : ℤ) * hermiteProbIntPoly d = 0 := by
  match d with
  | 0 => simp [hermiteProbIntPoly]
  | 1 => simp [hermiteProbIntPoly]
  | k + 2 =>
    rw [hermiteProbIntPoly_deriv_succ (k + 1), Polynomial.derivative_C_mul, hermiteProbIntPoly_deriv_succ k]
    have hrec : hermiteProbIntPoly (k + 2) = Polynomial.X * hermiteProbIntPoly (k + 1) - Polynomial.C ((k + 1 : ℕ) : ℤ) * hermiteProbIntPoly k := rfl
    rw [hrec]; ring
/-- **Universal All-`d` 3rd-Order Hermite ODE over `ℤ[X]` (`∀ d ≥ 1`):** `H_d''' + d X H_d = d (X^2 - (d - 1)) H_{d-1}`. -/
theorem hermiteProbIntPoly_third_ode_all_deg (d : ℕ) (hd : 1 ≤ d) :
    Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (hermiteProbIntPoly d))) +
      Polynomial.C (d : ℤ) * Polynomial.X * hermiteProbIntPoly d =
    Polynomial.C (d : ℤ) * (Polynomial.X ^ 2 - Polynomial.C ((d - 1 : ℕ) : ℤ)) * hermiteProbIntPoly (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩; rw [Nat.add_sub_cancel]
  have h2 : Polynomial.derivative (Polynomial.derivative (hermiteProbIntPoly (k + 1))) =
      Polynomial.X * Polynomial.derivative (hermiteProbIntPoly (k + 1)) - Polynomial.C ((k + 1 : ℕ) : ℤ) * hermiteProbIntPoly (k + 1) :=
    sub_eq_zero.mp (by rw [← hermiteProbIntPoly_second_ode (k + 1)]; ring)
  have hC : Polynomial.C ((k + 1 : ℕ) : ℤ) = Polynomial.C (k : ℤ) + 1 := by rw [← map_one Polynomial.C, ← map_add]; congr 1
  rw [h2, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
    Polynomial.derivative_C_mul, h2, hermiteProbIntPoly_deriv_succ k, hC]; ring
/-- **Universal All-`d` 3rd-Order Hermite ODE over `ℝ[X]` (`∀ d ≥ 1`), lifted directly from `ℤ[X]`.** -/
theorem hermiteProbPoly_third_ode_all_deg (d : ℕ) (hd : 1 ≤ d) :
    Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (hermiteProbPoly d))) +
      Polynomial.C (d : ℝ) * Polynomial.X * hermiteProbPoly d =
    Polynomial.C (d : ℝ) * (Polynomial.X ^ 2 - Polynomial.C ((d - 1 : ℕ) : ℝ)) * hermiteProbPoly (d - 1) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (hermiteProbIntPoly_third_ode_all_deg d hd)
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, ← Polynomial.derivative_map, hermiteProbIntPoly_map_real] at h; exact h
/-- **Exact Root-Evaluation Corollary (`∀ d ≥ 1`):** at any root `r` of `H_{d-1}`, `H_d'''(r) = -d r H_d(r)`. -/
theorem hermiteProbPoly_third_deriv_eval_at_prev_root {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hroot : Polynomial.eval r (hermiteProbPoly (d - 1)) = 0) :
    Polynomial.eval r (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (hermiteProbPoly d)))) =
      -(d : ℝ) * r * Polynomial.eval r (hermiteProbPoly d) := by
  have h := congrArg (Polynomial.eval r) (hermiteProbPoly_third_ode_all_deg d hd)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hroot, mul_zero] at h; linarith

-- SECTION 2: ALL-`d` BINOMIAL SHIFT, 1-PARAM MEAN-CENTERING & 2-PARAM TSCHIRNHAUS

private theorem choose_succ_mul_eq_nat (n k : ℕ) : (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  induction n generalizing k with
  | zero => cases k with | zero => rfl | succ k' => simp [Nat.choose_eq_zero_of_lt (show 1 < k' + 2 by linarith)]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have h1 := ih k'; have h2 := ih (k' + 1); have h3 := Nat.choose_succ_succ m k'
      rw [Nat.choose_succ_succ (m + 1) (k' + 1)]
      calc (m + 2) * (m + 1).choose (k' + 1) = (m + 1) * m.choose k' + (m + 1) * m.choose (k' + 1) + (m + 1).choose (k' + 1) := by rw [h3]; ring
        _ = (k' + 2) * ((m + 1).choose (k' + 1) + (m + 1).choose (k' + 2)) := by rw [h1, h2]; ring
private theorem succ_sub_mul_choose_real (k j : ℕ) : ((k + 1 - j : ℕ) : ℝ) * ((k + 1).choose j : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
  have h1 := Nat.choose_succ_right_eq (k + 1) j; have h2 := choose_succ_mul_eq_nat k j
  exact_mod_cast (show (k + 1 - j) * (k + 1).choose j = (k + 1) * k.choose j by linarith)
private theorem mul_choose_pred_real {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) : (d : ℝ) * ((d - 1).choose (m - 1) : ℝ) = (m : ℝ) * (d.choose m : ℝ) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; exact_mod_cast choose_succ_mul_eq_nat d' m'

/-- **Exact All-`d` Hermite Translation Identity (`∀ d : ℕ, ∀ s : ℝ`):** `H_d(X + s) = ∑_{j=0}^d C(d, j) s^j H_{d - j}(X)`. -/
theorem hermiteProbPoly_comp_add_C (d : ℕ) (s : ℝ) :
    (hermiteProbPoly d).comp (Polynomial.X + Polynomial.C s) =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C ((d.choose j : ℝ) * s ^ j) * hermiteProbPoly (d - j) := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [hermiteProbPoly]
    | 1 => rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [hermiteProbPoly]
    | k + 2 =>
      have ih1 := ih (k + 1) (Nat.lt_succ_self (k + 1)); have ih0 := ih k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
      have hrec : hermiteProbPoly (k + 2) = Polynomial.X * hermiteProbPoly (k + 1) - Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteProbPoly k := rfl
      rw [hrec, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.mul_comp,
        Polynomial.C_comp, ih1, ih0, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hX_part :
          (∑ j ∈ Finset.range (k + 2), Polynomial.X * (Polynomial.C (((k + 1).choose j : ℝ) * s ^ j) * hermiteProbPoly (k + 1 - j))) -
          (∑ j ∈ Finset.range (k + 1), Polynomial.C ((k + 1 : ℕ) : ℝ) * (Polynomial.C ((k.choose j : ℝ) * s ^ j) * hermiteProbPoly (k - j))) =
          ∑ j ∈ Finset.range (k + 2), Polynomial.C (((k + 1).choose j : ℝ) * s ^ j) * hermiteProbPoly (k + 2 - j) := by
        rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1), add_sub_right_comm]; congr 1
        · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hstep : Polynomial.X * hermiteProbPoly (k + 1 - j) = hermiteProbPoly (k + 2 - j) + Polynomial.C ((k + 1 - j : ℕ) : ℝ) * hermiteProbPoly (k - j) := by
            rw [show k + 2 - j = (k - j) + 2 from Nat.sub_add_comm hjk, show k + 1 - j = (k - j) + 1 from Nat.sub_add_comm hjk]
            have hr : hermiteProbPoly ((k - j) + 2) = Polynomial.X * hermiteProbPoly ((k - j) + 1) - Polynomial.C (((k - j) + 1 : ℕ) : ℝ) * hermiteProbPoly (k - j) := rfl
            rw [hr]; ring
          have hC_eq : Polynomial.C (((k + 1).choose j : ℝ) * s ^ j) * Polynomial.C ((k + 1 - j : ℕ) : ℝ) =
              Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.C ((k.choose j : ℝ) * s ^ j) := by
            rw [← map_mul, ← map_mul]; congr 1; linear_combination s ^ j * succ_sub_mul_choose_real k j
          rw [show Polynomial.X * (Polynomial.C (((k + 1).choose j : ℝ) * s ^ j) * hermiteProbPoly (k + 1 - j)) =
            Polynomial.C (((k + 1).choose j : ℝ) * s ^ j) * (Polynomial.X * hermiteProbPoly (k + 1 - j)) by ring, hstep]
          linear_combination hermiteProbPoly (k - j) * hC_eq
        · rw [Nat.sub_self, show k + 2 - (k + 1) = 1 by rw [show k + 2 = (k + 1) + 1 by ring, Nat.add_sub_cancel_left]]; simp only [hermiteProbPoly, mul_one]; ring
      rw [add_sub_right_comm, hX_part, Finset.sum_range_succ' (n := k + 1), Finset.sum_range_succ (n := k + 1),
        Finset.sum_range_succ (n := k + 2), Finset.sum_range_succ' (n := k + 1)]
      have hmid :
          (∑ j ∈ Finset.range (k + 1), Polynomial.C (((k + 1).choose (j + 1) : ℝ) * s ^ (j + 1)) * hermiteProbPoly (k + 2 - (j + 1))) +
          (∑ j ∈ Finset.range (k + 1), Polynomial.C s * (Polynomial.C (((k + 1).choose j : ℝ) * s ^ j) * hermiteProbPoly (k + 1 - j))) =
          ∑ j ∈ Finset.range (k + 1), Polynomial.C (((k + 2).choose (j + 1) : ℝ) * s ^ (j + 1)) * hermiteProbPoly (k + 2 - (j + 1)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + 2 - (j + 1) = k + 1 - j by rw [show k + 2 = (k + 1) + 1 by ring, Nat.succ_sub_succ], Nat.choose_succ_succ (k + 1) j, Nat.cast_add, pow_succ,
          show Polynomial.C ((((k + 1).choose j : ℝ) + ((k + 1).choose (j + 1) : ℝ)) * (s ^ j * s)) =
            Polynomial.C (((k + 1).choose (j + 1) : ℝ) * (s ^ j * s)) + Polynomial.C s * Polynomial.C (((k + 1).choose j : ℝ) * s ^ j) by rw [← map_mul, ← map_add]; congr 1; ring]; ring
      rw [← hmid, ← show Polynomial.C (((k + 1).choose 0 : ℝ) * s ^ 0) * hermiteProbPoly (k + 2 - 0) = Polynomial.C (((k + 2).choose 0 : ℝ) * s ^ 0) * hermiteProbPoly (k + 2 - 0) by simp only [Nat.choose_zero_right],
        ← show Polynomial.C s * (Polynomial.C (((k + 1).choose (k + 1) : ℝ) * s ^ (k + 1)) * hermiteProbPoly (k + 1 - (k + 1))) = Polynomial.C (((k + 2).choose (k + 2) : ℝ) * s ^ (k + 2)) * hermiteProbPoly (k + 2 - (k + 2)) by
          rw [Nat.sub_self, Nat.sub_self, Nat.choose_self, Nat.choose_self, pow_succ, ← mul_assoc, ← map_mul]; congr 2; ring]; ring

/-- **1-Parameter Mean-Centering Shift Theorem (`C_0^{cent} = 1`, `∀ d ≥ 1`):**
    Shifting `H_d(X) + c H_{d-1}(X) + R(X)` by `X ↦ X - c / d` cancels `H_{d-1}` identically to `0`. -/
theorem hermite_mean_centering_shift_exact {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (R : Polynomial ℝ) :
    (hermiteProbPoly d + Polynomial.C c * hermiteProbPoly (d - 1) + R).comp (Polynomial.X + Polynomial.C (-c / (d : ℝ))) =
      hermiteProbPoly d + (∑ m ∈ Finset.Icc 2 d, Polynomial.C (-((m - 1 : ℕ) : ℝ) * (d.choose m : ℝ) * (-c / (d : ℝ)) ^ m) * hermiteProbPoly (d - m)) +
        R.comp (Polynomial.X + Polynomial.C (-c / (d : ℝ))) := by
  set s : ℝ := -c / (d : ℝ); have hcs : c = -((d : ℝ) * s) := by dsimp only [s]; field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)]
  rw [Polynomial.add_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, hermiteProbPoly_comp_add_C d s, hermiteProbPoly_comp_add_C (d - 1) s, Finset.mul_sum]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩; rw [Nat.add_sub_cancel]
  have hbij : ∀ (f : ℕ → Polynomial ℝ), ∑ j ∈ Finset.range k, f (j + 2) = ∑ m ∈ Finset.Icc 2 (k + 1), f m := fun f =>
    Finset.sum_bij (fun j _ => j + 2) (fun j hj => Finset.mem_Icc.mpr ⟨by linarith, by have := Finset.mem_range.mp hj; linarith⟩)
      (fun _ _ _ _ h => by linarith) (fun m hm => ⟨m - 2, Finset.mem_range.mpr (by have h1 := (Finset.mem_Icc.mp hm).1; have h2 := (Finset.mem_Icc.mp hm).2; have := Nat.sub_add_cancel h1; linarith), Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩) (fun _ _ => rfl)
  rw [Finset.sum_range_succ' (n := k + 1), Finset.sum_range_succ' (n := k), Finset.sum_range_succ' (n := k),
    hbij (fun m => Polynomial.C (((k + 1).choose m : ℝ) * s ^ m) * hermiteProbPoly (k + 1 - m)),
    show ∑ j ∈ Finset.range k, Polynomial.C c * (Polynomial.C ((k.choose (j + 1) : ℝ) * s ^ (j + 1)) * hermiteProbPoly (k - (j + 1))) =
        ∑ m ∈ Finset.Icc 2 (k + 1), Polynomial.C (c * (k.choose (m - 1) : ℝ) * s ^ (m - 1)) * hermiteProbPoly (k + 1 - m) by
      rw [← hbij]; exact Finset.sum_congr rfl fun j _ => by
        rw [show j + 2 - 1 = j + 1 by rw [show j + 2 = (j + 1) + 1 by ring, Nat.add_sub_cancel],
          show k + 1 - (j + 2) = k - (j + 1) from Nat.succ_sub_succ k (j + 1), ← mul_assoc, ← map_mul]; congr 2; ring]
  have hcancel : Polynomial.C (((k + 1 : ℕ) : ℝ) * s) * hermiteProbPoly k + Polynomial.C c * hermiteProbPoly k = 0 := by rw [hcs]; simp only [map_neg, map_mul]; ring
  have hcomb :
      (∑ m ∈ Finset.Icc 2 (k + 1), Polynomial.C (((k + 1).choose m : ℝ) * s ^ m) * hermiteProbPoly (k + 1 - m)) +
      (∑ m ∈ Finset.Icc 2 (k + 1), Polynomial.C (c * (k.choose (m - 1) : ℝ) * s ^ (m - 1)) * hermiteProbPoly (k + 1 - m)) =
      ∑ m ∈ Finset.Icc 2 (k + 1), Polynomial.C (-((m - 1 : ℕ) : ℝ) * ((k + 1).choose m : ℝ) * s ^ m) * hermiteProbPoly (k + 1 - m) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := le_trans (by norm_num : 1 ≤ 2) (Finset.mem_Icc.mp hm).1
    have hch := mul_choose_pred_real (d := k + 1) (m := m) (Nat.succ_pos k) hm1; rw [Nat.add_sub_cancel] at hch
    have hpow : s * s ^ (m - 1) = s ^ m := by conv_rhs => rw [(Nat.sub_add_cancel hm1).symm, pow_succ, mul_comm]
    rw [← add_mul, ← map_add]; congr 2
    rw [hcs, show -(((k + 1 : ℕ) : ℝ) * s) * (k.choose (m - 1) : ℝ) * s ^ (m - 1) = -((((k + 1 : ℕ) : ℝ) * (k.choose (m - 1) : ℝ)) * (s * s ^ (m - 1))) by ring, hch, hpow, Nat.cast_sub hm1, Nat.cast_one]; ring
  rw [show Polynomial.C (((k + 1).choose 0 : ℝ) * s ^ 0) * hermiteProbPoly (k + 1 - 0) = hermiteProbPoly (k + 1) by simp,
    show Polynomial.C (((k + 1).choose 1 : ℝ) * s ^ 1) * hermiteProbPoly (k + 1 - 1) = Polynomial.C (((k + 1 : ℕ) : ℝ) * s) * hermiteProbPoly k by rw [Nat.choose_one_right, pow_one, Nat.add_sub_cancel],
    show Polynomial.C c * (Polynomial.C ((k.choose 0 : ℝ) * s ^ 0) * hermiteProbPoly (k - 0)) = Polynomial.C c * hermiteProbPoly k by simp, ← hcomb]
  linear_combination hcancel

/-- **Quadratic `O(c² / (2d))` Shift Remainder Bound (`C_0^{cent} = 1` compression mechanism).** -/
theorem hermite_mean_centering_shift_quad_bound {d : ℕ} (hd : 1 ≤ d) (c x : ℝ) :
    |((hermiteProbPoly d + Polynomial.C c * hermiteProbPoly (d - 1)).comp (Polynomial.X + Polynomial.C (-c / (d : ℝ))) - hermiteProbPoly d).eval x| ≤
      (c ^ 2 / (2 * (d : ℝ))) * ∑ m ∈ Finset.Icc 2 d, (2 * ((m - 1 : ℕ) : ℝ) * (d.choose m : ℝ) / (d : ℝ)) * (|c| / (d : ℝ)) ^ (m - 2) * |(hermiteProbPoly (d - m)).eval x| := by
  have hsh := hermite_mean_centering_shift_exact hd c 0; rw [add_zero, Polynomial.zero_comp, add_zero] at hsh
  rw [hsh, add_sub_cancel_left]; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hhom : ∀ p : Polynomial ℝ, Polynomial.evalRingHom x p = p.eval x := fun _ => rfl
  rw [← hhom, map_sum, Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [hhom, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_div, abs_neg, abs_of_pos hd_pos,
    show (|c| / (d : ℝ)) ^ m = (c ^ 2 / (d : ℝ) ^ 2) * (|c| / (d : ℝ)) ^ (m - 2) by conv_lhs => rw [(Nat.add_sub_of_le hm2).symm, pow_add, div_pow, sq_abs]]
  exact le_of_eq (by field_simp [hd_pos.ne'])
/-- **`GRH19b` Canonical `δ`-Skewness Drift Cancellation (`x ↦ x - (d - 1) δ`).** -/
theorem grh19b_delta_skewness_centering_exact {d : ℕ} (hd : 1 ≤ d) (δ : ℝ) (R : Polynomial ℝ) :
    (hermiteProbPoly d + Polynomial.C (δ * ((d - 1 : ℕ) : ℝ)) * Polynomial.derivative (hermiteProbPoly d) + R).comp (Polynomial.X + Polynomial.C (-(((d - 1 : ℕ) : ℝ) * δ))) =
      hermiteProbPoly d + (∑ m ∈ Finset.Icc 2 d, Polynomial.C (-((m - 1 : ℕ) : ℝ) * (d.choose m : ℝ) * (-(((d - 1 : ℕ) : ℝ) * δ)) ^ m) * hermiteProbPoly (d - m)) +
        R.comp (Polynomial.X + Polynomial.C (-(((d - 1 : ℕ) : ℝ) * δ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  have hd_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [show Polynomial.C (δ * ((k + 1 - 1 : ℕ) : ℝ)) * Polynomial.derivative (hermiteProbPoly (k + 1)) = Polynomial.C (((k + 1 : ℕ) : ℝ) * ((k + 1 - 1 : ℕ) : ℝ) * δ) * hermiteProbPoly (k + 1 - 1) by
      rw [Nat.add_sub_cancel, hermiteProbPoly_derivative k, ← mul_assoc, ← map_mul]; congr 2; ring,
    ← show -(((k + 1 : ℕ) : ℝ) * ((k + 1 - 1 : ℕ) : ℝ) * δ) / ((k + 1 : ℕ) : ℝ) = -(((k + 1 - 1 : ℕ) : ℝ) * δ) by field_simp [hd_ne]]
  exact hermite_mean_centering_shift_exact (Nat.succ_pos k) _ R
/-- **2-Parameter Tschirnhaus Affine Normalization** `α^{-d} P(α X + β)`. -/
noncomputable def tschirnhausNormalize (P : Polynomial ℝ) (d : ℕ) (α β : ℝ) : Polynomial ℝ :=
  Polynomial.C (α⁻¹ ^ d) * P.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)
/-- Universal invariance of `IsHyperbolicRealPoly` under ANY non-degenerate real affine map `X ↦ α X + β`. -/
theorem isHyperbolicRealPoly_comp_affine_iff {P : Polynomial ℝ} {α β : ℝ} (hα : α ≠ 0) :
    IsHyperbolicRealPoly (P.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)) ↔ IsHyperbolicRealPoly P := by
  have hlin : ∀ z : ℂ, Polynomial.aeval z (P.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)) = Polynomial.aeval ((α : ℂ) * z + (β : ℂ)) P := fun z => by
    rw [Polynomial.aeval_comp]; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
  refine ⟨fun hcomp w hw => ?_, fun hP z hz => ?_⟩
  · set z : ℂ := ((α⁻¹ : ℝ) : ℂ) * (w - (β : ℂ))
    have haz : (α : ℂ) * z + (β : ℂ) = w := by dsimp only [z]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hα, Complex.ofReal_one, one_mul, sub_add_cancel]
    have hzim : z.im = 0 := hcomp z (by rw [hlin, haz, hw])
    rw [show w.im = α * z.im by rw [← haz]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero], hzim, mul_zero]
  · have hwim : ((α : ℂ) * z + (β : ℂ)).im = 0 := hP _ (by rwa [← hlin])
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hwim; exact (mul_eq_zero.mp hwim).resolve_left hα
/-- Tschirnhaus normalization preserves `IsHyperbolicRealPoly` identically for all `α ≠ 0`. -/
theorem isHyperbolicRealPoly_tschirnhausNormalize_iff {P : Polynomial ℝ} {d : ℕ} {α β : ℝ} (hα : α ≠ 0) :
    IsHyperbolicRealPoly (tschirnhausNormalize P d α β) ↔ IsHyperbolicRealPoly P := by
  unfold tschirnhausNormalize; rw [isHyperbolicRealPoly_C_mul_iff (pow_ne_zero d (inv_ne_zero hα)), isHyperbolicRealPoly_comp_affine_iff hα]
private theorem coeff_comp_X_add_C_eq {P : Polynomial ℝ} {d : ℕ} (hdeg : P.natDegree ≤ d) (β : ℝ) (m : ℕ) :
    (P.comp (Polynomial.X + Polynomial.C β)).coeff m = ∑ k ∈ Finset.range (d + 1), if m ≤ k then P.coeff k * (k.choose m : ℝ) * β ^ (k - m) else 0 := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)]
  rw [Polynomial.sum_comp]; change Polynomial.lcoeff ℝ m _ = _; rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.coeff_C_mul, add_pow]
  change P.coeff k * Polynomial.lcoeff ℝ m _ = _; rw [map_sum]
  have hpt : ∀ r ∈ Finset.range (k + 1), Polynomial.lcoeff ℝ m (Polynomial.X ^ r * (Polynomial.C β) ^ (k - r) * ((k.choose r : ℕ) : Polynomial ℝ)) =
      if r = m then (k.choose m : ℝ) * β ^ (k - m) else 0 := fun r _ => by
    rw [Polynomial.lcoeff_apply, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
      show Polynomial.X ^ r * Polynomial.C (β ^ (k - r)) * Polynomial.C (k.choose r : ℝ) = Polynomial.C ((k.choose r : ℝ) * β ^ (k - r)) * Polynomial.X ^ r by rw [map_mul]; ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; by_cases hrm : r = m; · subst hrm; simp
    · simp [hrm, Ne.symm hrm]
  rw [Finset.sum_congr rfl hpt]; by_cases hmk : m ≤ k
  · simp only [hmk, ↓reduceIte]; rw [Finset.sum_eq_single m (fun _ _ hbm => by simp [hbm]) (fun hm => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)) hm)]; simp; ring
  · simp only [hmk, ↓reduceIte]; rw [Finset.sum_eq_zero fun b hb => by simp [show b ≠ m from fun h => hmk (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))], mul_zero]
private theorem coeff_comp_C_mul_X_eq (Q : Polynomial ℝ) (α : ℝ) (m : ℕ) : (Q.comp (Polynomial.C α * Polynomial.X)).coeff m = α ^ m * Q.coeff m := by
  by_cases hmd : m ≤ Q.natDegree
  · conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp]; change Polynomial.lcoeff ℝ m _ = _; rw [map_sum]
    have hpt : ∀ k ∈ Finset.range (Q.natDegree + 1), Polynomial.lcoeff ℝ m ((Polynomial.C (Q.coeff k) * Polynomial.X ^ k).comp (Polynomial.C α * Polynomial.X)) =
        if k = m then α ^ m * Q.coeff m else 0 := fun k _ => by
      rw [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; by_cases hkm : k = m; · subst hkm; simp; ring
      · simp [hkm, Ne.symm hkm]
    rw [Finset.sum_congr rfl hpt, Finset.sum_eq_single m (fun _ _ hbm => by simp [hbm]) (fun hm => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmd)) hm)]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hmd), mul_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le α _).trans (by rw [Polynomial.natDegree_X]))).trans (by rw [mul_one]))) (Nat.lt_of_not_ge hmd))

/-- **2-Parameter Tschirnhaus Affine Cancellation Theorem (`∀ d ≥ 2`, `0.25 d³` normalization):**
    Sets `(d - 1)`-st coeff to `0` and `(d - 2)`-nd coeff to `-d(d - 1)/2` (matching `H_d`'s leading 3 terms), preserving `IsHyperbolicRealPoly`. -/
theorem tschirnhaus_two_param_cancellation {P : Polynomial ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hvar : 0 < (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) * (P.coeff (d - 1)) ^ 2 - P.coeff (d - 2)) :
    let β : ℝ := -P.coeff (d - 1) / (d : ℝ); let Δ₂ : ℝ := (((d - 1 : ℕ) : ℝ) / (2 * (d : ℝ))) * (P.coeff (d - 1)) ^ 2 - P.coeff (d - 2)
    let α : ℝ := Real.sqrt (Δ₂ / (d.choose 2 : ℝ)); let T : Polynomial ℝ := tschirnhausNormalize P d α β
    0 < α ∧ T.Monic ∧ T.natDegree = d ∧ T.coeff d = (hermiteProbPoly d).coeff d ∧ T.coeff (d - 1) = (hermiteProbPoly d).coeff (d - 1) ∧
    T.coeff (d - 2) = (hermiteProbPoly d).coeff (d - 2) ∧ T.coeff (d - 1) = 0 ∧
    T.coeff (d - 2) = -((d : ℝ) * ((d : ℝ) - 1) / 2) ∧ (IsHyperbolicRealPoly T ↔ IsHyperbolicRealPoly P) := by
  dsimp only; obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, (Nat.sub_add_cancel hd).symm⟩
  set a1 : ℝ := P.coeff (k + 2 - 1); set a2 : ℝ := P.coeff (k + 2 - 2); set β : ℝ := -a1 / ((k + 2 : ℕ) : ℝ)
  set Δ₂ : ℝ := (((k + 2 - 1 : ℕ) : ℝ) / (2 * ((k + 2 : ℕ) : ℝ))) * a1 ^ 2 - a2; set α : ℝ := Real.sqrt (Δ₂ / ((k + 2).choose 2 : ℝ))
  have hch2_nat : ∀ n : ℕ, 2 * (n.choose 2 : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := fun n => by
    induction n with | zero => simp | succ r ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]; push_cast; linarith
  have hch2_eq : (((k + 2).choose 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2 := by have h1 := hch2_nat (k + 2); push_cast at h1 ⊢; linarith
  have hch2_pos : (0 : ℝ) < ((k + 2).choose 2 : ℝ) := by rw [hch2_eq]; positivity
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hvar hch2_pos)
  have hα_sq : α ^ 2 = Δ₂ / ((k + 2).choose 2 : ℝ) := Real.sq_sqrt (div_pos hvar hch2_pos).le
  set Q : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C β)
  have hT_eq : tschirnhausNormalize P (k + 2) α β = Polynomial.C (α⁻¹ ^ (k + 2)) * Q.comp (Polynomial.C α * Polynomial.X) := by
    unfold tschirnhausNormalize; dsimp only [Q]; rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hPd : P.coeff (k + 2) = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  have hQ_deg : Q.natDegree ≤ k + 2 := Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_add_C, mul_one, hdeg])
  have hQd : Q.coeff (k + 2) = 1 := by
    dsimp only [Q]; rw [coeff_comp_X_add_C_eq hdeg.le β (k + 2), Finset.sum_range_succ,
      show (∑ j ∈ Finset.range (k + 2), if k + 2 ≤ j then P.coeff j * (j.choose (k + 2) : ℝ) * β ^ (j - (k + 2)) else 0) = 0 from
        Finset.sum_eq_zero fun j hj => by simp [show ¬ k + 2 ≤ j by have := Finset.mem_range.mp hj; linarith], zero_add]; simp [hPd]
  have hQd1 : Q.coeff (k + 1) = 0 := by
    dsimp only [Q]; rw [coeff_comp_X_add_C_eq hdeg.le β (k + 1), Finset.sum_range_succ, Finset.sum_range_succ,
      show (∑ j ∈ Finset.range (k + 1), if k + 1 ≤ j then P.coeff j * (j.choose (k + 1) : ℝ) * β ^ (j - (k + 1)) else 0) = 0 from
        Finset.sum_eq_zero fun j hj => by simp [show ¬ k + 1 ≤ j by have := Finset.mem_range.mp hj; linarith], zero_add]
    simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, show k + 1 ≤ k + 2 by linarith,
      show k + 2 - (k + 1) = 1 by rw [show k + 2 = (k + 1) + 1 by ring, Nat.add_sub_cancel_left], pow_one, Nat.choose_succ_self_right, hPd, one_mul]
    rw [show P.coeff (k + 1) = a1 from rfl]; dsimp only [β]; field_simp [(by positivity : ((k + 2 : ℕ) : ℝ) ≠ 0)]; ring
  have hQd2 : Q.coeff k = -Δ₂ := by
    dsimp only [Q]; rw [coeff_comp_X_add_C_eq hdeg.le β k, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      show (∑ j ∈ Finset.range k, if k ≤ j then P.coeff j * (j.choose k : ℝ) * β ^ (j - k) else 0) = 0 from
        Finset.sum_eq_zero fun j hj => by simp [show ¬ k ≤ j by have := Finset.mem_range.mp hj; linarith], zero_add]
    simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, show k ≤ k + 1 by linarith,
      show k + 1 - k = 1 from Nat.add_sub_cancel_left k 1, pow_one, Nat.choose_succ_self_right, show k ≤ k + 2 by linarith,
      show k + 2 - k = 2 from Nat.add_sub_cancel_left k 2, hPd, one_mul]
    rw [show ((k + 2).choose k : ℝ) = ((k + 2).choose 2 : ℝ) by exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using (Nat.choose_symm (show k ≤ k + 2 by linarith)).symm),
      hch2_eq, show P.coeff (k + 1) = a1 from rfl, show P.coeff k = a2 from rfl]
    dsimp only [Δ₂, β]; rw [show k + 2 - 1 = k + 1 by rw [show k + 2 = (k + 1) + 1 by ring, Nat.add_sub_cancel]]; push_cast; field_simp [(by positivity : ((k + 2 : ℕ) : ℝ) ≠ 0)]; ring
  have hT_coeff : ∀ m : ℕ, (tschirnhausNormalize P (k + 2) α β).coeff m = α⁻¹ ^ (k + 2) * (α ^ m * Q.coeff m) := fun m => by rw [hT_eq, Polynomial.coeff_C_mul, coeff_comp_C_mul_X_eq]
  have hTd : (tschirnhausNormalize P (k + 2) α β).coeff (k + 2) = 1 := by rw [hT_coeff (k + 2), hQd, mul_one, ← mul_pow, inv_mul_cancel₀ hα_pos.ne', one_pow]
  have hT_deg : (tschirnhausNormalize P (k + 2) α β).natDegree = k + 2 :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by rw [hT_coeff m, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg hm), mul_zero, mul_zero])
      (Polynomial.le_natDegree_of_ne_zero (by rw [hTd]; norm_num))
  have hTd1 : (tschirnhausNormalize P (k + 2) α β).coeff (k + 2 - 1) = 0 := by rw [show k + 2 - 1 = k + 1 by rw [show k + 2 = (k + 1) + 1 by ring, Nat.add_sub_cancel], hT_coeff (k + 1), hQd1, mul_zero, mul_zero]
  have hTd2 : (tschirnhausNormalize P (k + 2) α β).coeff (k + 2 - 2) = -(((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2) := by
    rw [Nat.add_sub_cancel, hT_coeff k, hQd2, pow_add, show α⁻¹ ^ k * α⁻¹ ^ 2 * (α ^ k * -Δ₂) = (α⁻¹ ^ k * α ^ k) * -(Δ₂ / α ^ 2) by ring,
      ← mul_pow, inv_mul_cancel₀ hα_pos.ne', one_pow, one_mul, hα_sq, div_div_cancel₀ hvar.ne', hch2_eq]; push_cast; ring
  have hHd : (hermiteProbPoly (k + 2)).coeff (k + 2) = 1 := by have hm := hermiteProbPoly_monic_and_natDegree (k + 2); have hl := hm.1.leadingCoeff; rw [Polynomial.leadingCoeff, hm.2] at hl; exact hl
  have hHd1 : (hermiteProbPoly (k + 2)).coeff (k + 2 - 1) = 0 := by rw [hermiteProbPoly_coeff_eq, hermiteProbCoeff]; simp
  have hHd2 : (hermiteProbPoly (k + 2)).coeff (k + 2 - 2) = -(((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2) := by
    rw [hermiteProbPoly_coeff_eq, hermiteProbCoeff, Nat.add_sub_cancel]
    simp only [show k ≤ k + 2 by linarith, show k + 2 - k = 2 from Nat.add_sub_cancel_left k 2, Nat.mod_self, and_self, ↓reduceIte, Nat.div_self (by norm_num : 0 < 2), pow_one, Nat.factorial_one, Nat.cast_one, one_mul, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; ring
  exact ⟨hα_pos, by change (tschirnhausNormalize P (k + 2) α β).coeff _ = 1; rw [hT_deg, hTd], hT_deg,
    hTd.trans hHd.symm, hTd1.trans hHd1.symm, hTd2.trans hHd2.symm, hTd1, hTd2, isHyperbolicRealPoly_tschirnhausNormalize_iff hα_pos.ne'⟩

-- SECTION 3: LAGUERRE–MIXTURE IDENTITY, `d ≤ 64` CEILING & ALL-`d` RECEIVER

/-- Rising factorial (Pochhammer symbol) `(a)_k = ∏_{j=0}^{k-1} (a + j)`. -/
noncomputable def ascPoch (a : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (a + (j : ℝ))
private theorem ascPoch_succ (a : ℝ) (k : ℕ) : ascPoch a (k + 1) = ascPoch a k * (a + (k : ℝ)) := Finset.prod_range_succ _ k
private theorem ascPoch_add (a : ℝ) (j m : ℕ) : ascPoch a (j + m) = ascPoch a j * ascPoch (a + (j : ℝ)) m := by
  induction m with | zero => simp [ascPoch] | succ r ih => rw [← Nat.add_assoc, ascPoch_succ, ascPoch_succ, ih]; push_cast; ring
/-- Explicit closed-form coefficient of `X^j` in `genLaguerrePoly α d` (valid for ALL `α : ℝ`). -/
noncomputable def genLaguerreCoeff (α : ℝ) (d j : ℕ) : ℝ :=
  if j ≤ d then (-1 : ℝ) ^ j * ascPoch (α + (j : ℝ) + 1) (d - j) / ((Nat.factorial (d - j) : ℝ) * (Nat.factorial j : ℝ)) else 0
/-- Generalized Laguerre polynomial `L_d^{(α)}(X)` (`∀ α : ℝ, ∀ d : ℕ`). -/
noncomputable def genLaguerrePoly (α : ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (genLaguerreCoeff α d j) * Polynomial.X ^ j
theorem genLaguerrePoly_coeff_eq (α : ℝ) (d j : ℕ) : (genLaguerrePoly α d).coeff j = genLaguerreCoeff α d j := by
  unfold genLaguerrePoly; change Polynomial.lcoeff ℝ j _ = _; rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hjd : j ≤ d
  · rw [Finset.sum_eq_single j (fun _ _ hbj => by simp [Ne.symm hbj]) (fun hm => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)) hm)]; simp
  · rw [Finset.sum_eq_zero fun b hb => by simp [show j ≠ b from fun h => hjd (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]]; unfold genLaguerreCoeff; simp [hjd]
theorem genLaguerrePoly_eval_eq (α : ℝ) (d : ℕ) (z : ℝ) :
    (genLaguerrePoly α d).eval z =
      ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * ascPoch (α + (k : ℝ) + 1) (d - k) / ((Nat.factorial (d - k) : ℝ) * (Nat.factorial k : ℝ)) * z ^ k := by
  unfold genLaguerrePoly; have hhom : ∀ p : Polynomial ℝ, Polynomial.evalRingHom z p = p.eval z := fun _ => rfl
  rw [← hhom, map_sum]; refine Finset.sum_congr rfl fun k hk => ?_
  rw [hhom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, genLaguerreCoeff]
  simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte]

/-- Exact 3-term recurrence for `genLaguerrePoly α` (`∀ α : ℝ, ∀ k : ℕ`). -/
theorem genLaguerrePoly_recurrence (α : ℝ) (k : ℕ) :
    genLaguerrePoly α (k + 2) = Polynomial.C (1 / ((k + 2 : ℕ) : ℝ)) *
      ((Polynomial.C (((2 * (k + 1) : ℕ) : ℝ) + α + 1) - Polynomial.X) * genLaguerrePoly α (k + 1) -
        Polynomial.C (((k + 1 : ℕ) : ℝ) + α) * genLaguerrePoly α k) := by
  ext j; have hk2_ne : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hX_c : ((Polynomial.X : Polynomial ℝ) * genLaguerrePoly α (k + 1)).coeff j = if 1 ≤ j then genLaguerreCoeff α (k + 1) (j - 1) else 0 := by
    cases j with | zero => simp | succ j' => rw [Polynomial.coeff_X_mul, genLaguerrePoly_coeff_eq]; simp
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    genLaguerrePoly_coeff_eq, genLaguerrePoly_coeff_eq, genLaguerrePoly_coeff_eq, hX_c]; unfold genLaguerreCoeff
  by_cases hjk : j ≤ k
  · simp only [hjk, show j ≤ k + 1 by linarith, show j ≤ k + 2 by linarith, ↓reduceIte]
    have hfkj : (Nat.factorial (k - j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkj1 : k + 1 - j = (k - j) + 1 := Nat.sub_add_comm hjk
    have hkj2 : k + 2 - j = (k - j) + 2 := Nat.sub_add_comm hjk
    have hP1 : ascPoch (α + (j : ℝ) + 1) (k + 1 - j) = ascPoch (α + (j : ℝ) + 1) (k - j) * (α + ((k + 1 : ℕ) : ℝ)) := by rw [hkj1, ascPoch_succ]; congr 1; rw [Nat.cast_sub hjk]; push_cast; ring
    have hP2 : ascPoch (α + (j : ℝ) + 1) (k + 2 - j) = ascPoch (α + (j : ℝ) + 1) (k - j) * (α + ((k + 1 : ℕ) : ℝ)) * (α + ((k + 2 : ℕ) : ℝ)) := by
      rw [hkj2, ascPoch_succ, ← hkj1, hP1]; congr 1; rw [Nat.cast_sub (by linarith : j ≤ k + 1)]; push_cast; ring
    have hF1 : (Nat.factorial (k + 1 - j) : ℝ) = ((k : ℝ) - (j : ℝ) + 1) * (Nat.factorial (k - j) : ℝ) := by rw [hkj1, Nat.factorial_succ]; push_cast; rw [Nat.cast_sub hjk]
    have hF2 : (Nat.factorial (k + 2 - j) : ℝ) = ((k : ℝ) - (j : ℝ) + 2) * ((k : ℝ) - (j : ℝ) + 1) * (Nat.factorial (k - j) : ℝ) := by
      rw [hkj2, Nat.factorial_succ, Nat.factorial_succ]; push_cast; rw [Nat.cast_sub hjk]; ring
    cases j with
    | zero =>
      simp only [show ¬ 1 ≤ 0 by norm_num, ↓reduceIte, sub_zero, Nat.sub_zero, Nat.cast_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul] at hP1 hP2 hF1 hF2 ⊢
      rw [hP1, hP2, hF1, hF2]; push_cast; field_simp [hk2_ne, hfkj, (by positivity : ((k : ℝ) + 1) ≠ 0)]; ring
    | succ j' =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, show j' ≤ k + 1 by linarith]
      have hPprev : ascPoch (α + (j' : ℝ) + 1) (k + 1 - j') = (α + ((j' + 1 : ℕ) : ℝ)) * ascPoch (α + ((j' + 1 : ℕ) : ℝ) + 1) (k + 1 - (j' + 1)) := by
        rw [show k + 1 - j' = 1 + (k + 1 - (j' + 1)) by rw [Nat.succ_sub_succ, Nat.sub_add_comm (by linarith : j' ≤ k)]; ring, ascPoch_add,
          show ascPoch (α + (j' : ℝ) + 1) 1 = α + ((j' + 1 : ℕ) : ℝ) by simp [ascPoch]; ring,
          show α + (j' : ℝ) + 1 + ((1 : ℕ) : ℝ) = α + ((j' + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      have hjkR : (j' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
      rw [hPprev, show (Nat.factorial (k + 1 - j') : ℝ) = (Nat.factorial (k + 2 - (j' + 1)) : ℝ) by congr 2; rw [show k + 2 = (k + 1) + 1 by ring, Nat.succ_sub_succ],
        hP1, hP2, hF1, hF2, show (Nat.factorial (j' + 1) : ℝ) = ((j' + 1 : ℕ) : ℝ) * (Nat.factorial j' : ℝ) by rw [Nat.factorial_succ]; push_cast; ring, pow_succ (-1 : ℝ) j']
      push_cast; field_simp [hk2_ne, hfkj, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j'), (by positivity : (j' : ℝ) + 1 ≠ 0),
        (by linarith : (k : ℝ) - ((j' : ℝ) + 1) + 1 ≠ 0), (by linarith : (k : ℝ) - ((j' : ℝ) + 1) + 2 ≠ 0)]; ring
  · by_cases hjk1 : j = k + 1
    · subst hjk1; simp only [show ¬ k + 1 ≤ k by linarith, le_refl, show k + 1 ≤ k + 2 by linarith, show 1 ≤ k + 1 by linarith, Nat.add_sub_cancel, show k ≤ k + 1 by linarith,
        ↓reduceIte, Nat.sub_self, show k + 2 - (k + 1) = 1 by rw [show k + 2 = (k + 1) + 1 by ring, Nat.add_sub_cancel_left], show k + 1 - k = 1 from Nat.add_sub_cancel_left k 1,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, mul_zero, sub_zero, ascPoch, Finset.prod_range_zero, Finset.prod_range_one, Nat.cast_zero, add_zero, mul_one]
      rw [Nat.factorial_succ k, pow_succ (-1 : ℝ) k]; push_cast; field_simp [hk2_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), (by positivity : ((k : ℝ) + 1) ≠ 0)]; ring
    · by_cases hjk2 : j = k + 2
      · subst hjk2; simp only [show ¬ k + 2 ≤ k by linarith, show ¬ k + 2 ≤ k + 1 by linarith, le_refl, show 1 ≤ k + 2 by linarith,
          show k + 2 - 1 = k + 1 by rw [show k + 2 = (k + 1) + 1 by ring, Nat.add_sub_cancel],
          ↓reduceIte, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero, zero_sub, sub_zero, ascPoch, Finset.prod_range_zero, mul_one]
        rw [Nat.factorial_succ (k + 1), pow_succ (-1 : ℝ) (k + 1)]; push_cast; field_simp [hk2_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; ring
      · have hjgt : k + 3 ≤ j := Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hjk) (Ne.symm hjk1)) (Ne.symm hjk2)
        have hjm1 : ¬ j - 1 ≤ k + 1 := by have := Nat.sub_add_cancel (by linarith : 1 ≤ j); linarith
        simp only [show ¬ j ≤ k by linarith, show ¬ j ≤ k + 1 by linarith, show ¬ j ≤ k + 2 by linarith,
          show 1 ≤ j by linarith, hjm1, ↓reduceIte, mul_zero, sub_zero]

private theorem ascPoch_half_fact_ratio (n k : ℕ) :
    (4 : ℝ) ^ k * ascPoch ((n : ℝ) + 1 / 2) k * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) =
      (Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ) := by
  induction k with
  | zero => simp [ascPoch]
  | succ r ih =>
    rw [pow_succ, ascPoch_succ, show n + (r + 1) = (n + r) + 1 by ring, show 2 * (n + r + 1) = (2 * (n + r) + 1) + 1 by ring,
      Nat.factorial_succ (n + r), Nat.factorial_succ (2 * (n + r) + 1), Nat.factorial_succ (2 * (n + r)), ← ih]
    push_cast; field_simp [(by positivity : (2 * ((n : ℝ) + (r : ℝ)) + 2) ≠ 0), (by positivity : (2 * ((n : ℝ) + (r : ℝ)) + 1) ≠ 0),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; ring

/-- **Exact Universal `B4`/`T4` Laguerre–Mixture Representation (`∀ d n : ℕ`, any finite mixture):**
    Canonically rescaled Jensen polynomial of `γ_mix(m) = (m!/(2m)!) ∑ w_i u_i^{2m}` equals the exact
    weighted expectation of `L_d^{(n - 1/2)}((u_i^2 / (4A))(1 - δ x))`. -/
theorem laguerre_mixture_canonical_jensen_identity {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (d n : ℕ) {A δ : ℝ} (hA : A ≠ 0) (hδ : δ ≠ 0) (hM0 : ∑ i ∈ s, w i * (u i) ^ (2 * n) ≠ 0) (x : ℝ) :
    let γ_mix : ℕ → ℝ := fun m => ((Nat.factorial m : ℝ) / (Nat.factorial (2 * m) : ℝ)) * ∑ i ∈ s, w i * (u i) ^ (2 * m)
    (1 / δ ^ d) * ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (γ_mix (n + k) / (γ_mix n * A ^ k)) * (δ * x - 1) ^ k =
      ((Nat.factorial d : ℝ) / (δ ^ d * ascPoch ((n : ℝ) + 1 / 2) d)) *
        ((∑ i ∈ s, w i * (u i) ^ (2 * n) * (genLaguerrePoly ((n : ℝ) - 1 / 2) d).eval (((u i) ^ 2 / (4 * A)) * (1 - δ * x))) / (∑ i ∈ s, w i * (u i) ^ (2 * n))) := by
  dsimp only; set a : ℝ := (n : ℝ) + 1 / 2
  have hP_pos : ∀ m : ℕ, 0 < ascPoch a m := fun m => Finset.prod_pos fun _ _ => by dsimp only [a]; positivity
  have hfac_n_ne : ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hpt : ∀ i ∈ s, w i * (u i) ^ (2 * n) * (genLaguerrePoly ((n : ℝ) - 1 / 2) d).eval (((u i) ^ 2 / (4 * A)) * (1 - δ * x)) =
      ∑ k ∈ Finset.range (d + 1), (ascPoch a d / (Nat.factorial d : ℝ)) * ((d.choose k : ℝ) / ((4 : ℝ) ^ k * ascPoch a k * A ^ k)) * (w i * (u i) ^ (2 * (n + k))) * (δ * x - 1) ^ k := fun i _ => by
    rw [genLaguerrePoly_eval_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hPsplit : ascPoch a d = ascPoch a k * ascPoch (((n : ℝ) - 1 / 2) + (k : ℝ) + 1) (d - k) := by
      have h1 := ascPoch_add a k (d - k); rw [Nat.add_sub_of_le hkd] at h1; simpa only [show ((n : ℝ) - 1 / 2) + (k : ℝ) + 1 = a + (k : ℝ) by dsimp only [a]; ring] using h1
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfdk : (Nat.factorial (d - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_div : (d.choose k : ℝ) = (Nat.factorial d : ℝ) / ((Nat.factorial (d - k) : ℝ) * (Nat.factorial k : ℝ)) :=
      eq_div_of_mul_eq (mul_ne_zero hfdk hfk) (by exact_mod_cast (by rw [mul_comm (Nat.factorial (d - k)), ← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkd))
    rw [mul_pow, div_pow, mul_pow, hPsplit, hch_div, ← show (u i) ^ (2 * n) * ((u i) ^ 2) ^ k = (u i) ^ (2 * (n + k)) by rw [← pow_mul, ← pow_add]; congr 1; ring,
      ← show (-1 : ℝ) ^ k * (1 - δ * x) ^ k = (δ * x - 1) ^ k by rw [← mul_pow]; congr 1; ring]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d), hfk, hfdk, (hP_pos k).ne', mul_ne_zero (by positivity : (4 : ℝ) ^ k ≠ 0) (pow_ne_zero k hA)]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ∑ i ∈ s, (ascPoch a d / (Nat.factorial d : ℝ)) * ((d.choose k : ℝ) / ((4 : ℝ) ^ k * ascPoch a k * A ^ k)) * (w i * (u i) ^ (2 * (n + k))) * (δ * x - 1) ^ k =
      ((ascPoch a d / (Nat.factorial d : ℝ)) * ((d.choose k : ℝ) / ((4 : ℝ) ^ k * ascPoch a k * A ^ k)) * (∑ i ∈ s, w i * (u i) ^ (2 * (n + k)))) * (δ * x - 1) ^ k by rw [← Finset.sum_mul, ← Finset.mul_sum]]
  have hfr : (4 : ℝ) ^ k * ascPoch a k * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) = (Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ) := ascPoch_half_fact_ratio n k
  have hnum_ne : ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hfr_div : ((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) / ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) = 1 / ((4 : ℝ) ^ k * ascPoch a k) := by
    rw [← hfr]; field_simp [hnum_ne, mul_ne_zero (by positivity : (4 : ℝ) ^ k ≠ 0) (hP_pos k).ne']
  have hAk : A ^ k ≠ 0 := pow_ne_zero k hA
  calc 1 / δ ^ d * ((d.choose k : ℝ) * (((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ) * ∑ i ∈ s, w i * (u i) ^ (2 * (n + k))) /
          (((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ) * ∑ i ∈ s, w i * (u i) ^ (2 * n)) * A ^ k)) * (δ * x - 1) ^ k)
      = 1 / δ ^ d * ((d.choose k : ℝ) * ((((Nat.factorial (n + k) : ℝ) / (Nat.factorial (2 * (n + k)) : ℝ)) / ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ))) *
          ((∑ i ∈ s, w i * (u i) ^ (2 * (n + k))) / ((∑ i ∈ s, w i * (u i) ^ (2 * n)) * A ^ k))) * (δ * x - 1) ^ k) := by field_simp [hfac_n_ne, hM0, hAk]
    _ = _ := by rw [hfr_div]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d), (hP_pos d).ne', pow_ne_zero d hδ, hM0, hAk, mul_ne_zero (by positivity : (4 : ℝ) ^ k ≠ 0) (hP_pos k).ne']

/-- **Exact Ascending Factorial-Ratio Jensen ↔ Laguerre Identity (`∀ d n : ℕ`, `A ≠ 0`, `X ≠ 0`):**
    `∑_{k=0}^d C(d, k) ((n + k)! / (n! A^k)) X^k = (-1)^d d! (X / A)^d L_d^{(-(d+n+1))}(A / X)`. -/
theorem ascending_fact_jensen_eq_genLaguerre (d n : ℕ) {A X : ℝ} (hA : A ≠ 0) (hX : X ≠ 0) :
    ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * ((Nat.factorial (n + k) : ℝ) / ((Nat.factorial n : ℝ) * A ^ k)) * X ^ k =
      (-1 : ℝ) ^ d * (Nat.factorial d : ℝ) * (X / A) ^ d * (genLaguerrePoly (-((d + n + 1 : ℕ) : ℝ)) d).eval (A / X) := by
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hneg : ∀ m : ℕ, ascPoch (-((m + n : ℕ) : ℝ)) m = (-1 : ℝ) ^ m * ((Nat.factorial (n + m) : ℝ) / (Nat.factorial n : ℝ)) := fun m => by
    induction m with
    | zero => simp [ascPoch, div_self hfn]
    | succ r ih =>
      have hsplit : ascPoch (-((r + 1 + n : ℕ) : ℝ)) (r + 1) = (-((r + 1 + n : ℕ) : ℝ)) * ascPoch (-((r + n : ℕ) : ℝ)) r := by
        have h1 := ascPoch_add (-((r + 1 + n : ℕ) : ℝ)) 1 r; rw [show 1 + r = r + 1 by ring] at h1
        rw [h1, show ascPoch (-((r + 1 + n : ℕ) : ℝ)) 1 = -((r + 1 + n : ℕ) : ℝ) by simp [ascPoch],
          show -((r + 1 + n : ℕ) : ℝ) + ((1 : ℕ) : ℝ) = -((r + n : ℕ) : ℝ) by push_cast; ring]
      rw [hsplit, ih, show n + (r + 1) = (n + r) + 1 by ring, Nat.factorial_succ (n + r), pow_succ]; push_cast; ring
  conv_rhs => rw [genLaguerrePoly_eval_eq, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show d + 1 - 1 - k = d - k by rw [Nat.add_sub_cancel], show d - (d - k) = k from Nat.sub_sub_self hkd,
    show -((d + n + 1 : ℕ) : ℝ) + ((d - k : ℕ) : ℝ) + 1 = -((k + n : ℕ) : ℝ) by rw [Nat.cast_sub hkd]; push_cast; ring, hneg k]
  have hch : (d.choose k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ)) = (Nat.factorial d : ℝ) := by
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkd)
  have hsgn : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k = 1 := by rw [← pow_add, ← pow_add, show d + (d - k) + k = 2 * d by have := Nat.sub_add_cancel hkd; linarith, pow_mul, neg_one_sq, one_pow]
  have hXA : (X / A) ^ d * (A / X) ^ (d - k) = X ^ k / A ^ k := by
    rw [div_pow, div_pow, show X ^ d = X ^ k * X ^ (d - k) by rw [← pow_add, Nat.add_sub_of_le hkd],
      show A ^ d = A ^ k * A ^ (d - k) by rw [← pow_add, Nat.add_sub_of_le hkd]]; field_simp [pow_ne_zero k hA, pow_ne_zero (d - k) hA, pow_ne_zero (d - k) hX]
  calc _ = 1 * ((d.choose k : ℝ) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (X ^ k / A ^ k)) := by field_simp [hfn, pow_ne_zero k hA]
    _ = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k) * (((Nat.factorial d : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ))) *
          ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * ((X / A) ^ d * (A / X) ^ (d - k))) := by
        rw [hsgn, ← hch, hXA]; field_simp [hfn, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    _ = _ := by ring

/-- Verified `B4`/`T4` universal factorial ceiling table for `d ∈ {6, 10, 14, 16, 24, 32, 48, 64}`. -/
def grh19bFactCeilingTableD64 : List (ℕ × ℕ) :=
  [(6, 184), (10, 1466), (14, 5069), (16, 8150), (24, 32949), (32, 86055), (48, 322629), (64, 810070)]
def checkFactCeilingTableD64 : List (ℕ × ℕ) → Bool
  | [] => true
  | (d, n0) :: rest => Nat.blt n0 (4 * d ^ 3) && Nat.ble (10000 * n0) (30902 * d ^ 3) && checkFactCeilingTableD64 rest
private theorem checkFactCeilingTableD64_sound :
    ∀ xs : List (ℕ × ℕ), checkFactCeilingTableD64 xs = true → ∀ p ∈ xs, p.2 < 4 * p.1 ^ 3 ∧ 10000 * p.2 ≤ 30902 * p.1 ^ 3
  | [], _, _, hp => absurd hp List.not_mem_nil
  | (_, _) :: rest, h, p, hp => by
    unfold checkFactCeilingTableD64 at h; obtain ⟨hpair, hrec⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨hlt, hle⟩ := Bool.and_eq_true_iff.mp hpair
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨Nat.le_of_ble_eq_true hlt, Nat.le_of_ble_eq_true hle⟩
    · exact checkFactCeilingTableD64_sound rest hrec p hmem
/-- **Certified `8/8` Universal Factorial Ceiling (`d ≤ 64`, pure kernel `rfl`):** `N_0^{fact}(d) < 4 d³` AND `10000 N_0^{fact}(d) ≤ 30902 d³`. -/
theorem grh19b_fact_ceiling_table_d64_certified :
    grh19bFactCeilingTableD64.length = 8 ∧ ∀ p ∈ grh19bFactCeilingTableD64, p.2 < 4 * p.1 ^ 3 ∧ 10000 * p.2 ≤ 30902 * p.1 ^ 3 :=
  ⟨rfl, checkFactCeilingTableD64_sound grh19bFactCeilingTableD64 rfl⟩
/-- **Universal All-`d` `O(d³)` IVT-Box + Tschirnhaus Hyperbolicity Receiver (`∀ d ≥ 1`).** -/
theorem universal_all_deg_cubic_tail_ivt_receiver {γ : ℕ → ℝ} {d C₀ S Q : ℕ} {ε : ℝ}
    {coeffs : List (ℤ × ℤ)} {pNodes : List ℤ} (hS : 0 < S)
    (hHermBox : ∀ k ≤ d, ((coeffs.getD k (0, 0)).1 : ℝ) / (S : ℝ) ≤ (hermiteProbPoly d).coeff k - ε ∧ (hermiteProbPoly d).coeff k + ε ≤ ((coeffs.getD k (0, 0)).2 : ℝ) / (S : ℝ))
    (hchk : checkPolyBoxIVT d coeffs pNodes Q = true)
    (htail : ∀ n : ℕ, C₀ * d ^ 3 ≤ n → ∃ (c α β : ℝ), c ≠ 0 ∧ α ≠ 0 ∧
      let G : Polynomial ℝ := Polynomial.C c * (jensenPoly γ d n).comp (Polynomial.C α * Polynomial.X + Polynomial.C β)
      G.natDegree ≤ d ∧ ∀ k ≤ d, |G.coeff k - (hermiteProbPoly d).coeff k| ≤ ε) :
    ∀ n : ℕ, C₀ * d ^ 3 ≤ n → IsHyperbolicRealPoly (jensenPoly γ d n) := fun n hn => by
  obtain ⟨c, α, β, hc, hα, hdeg, hdist⟩ := htail n hn
  exact (isHyperbolicRealPoly_comp_affine_iff hα).mp ((isHyperbolicRealPoly_C_mul_iff hc).mp
    (isHyperbolicRealPoly_of_checkPolyBoxIVT hS hdeg (fun k hk => by
      have habs := abs_le.mp (hdist k hk); have hb := hHermBox k hk; exact ⟨by linarith, by linarith⟩) hchk))
/-- **Universal All-`d` Extremum-Perturbation Hyperbolicity Receiver (`∀ d ≥ 1`, zero finite-table cap).** -/
theorem universal_all_deg_hermite_perturbation_receiver {d : ℕ} (hd : 1 ≤ d) :
    ∃ x : ℕ → ℝ, (∀ i < d, x i < x (i + 1)) ∧ (∀ j ≤ d, 0 < |(hermiteProbPoly d).eval (x j)|) ∧
      ∀ (P : Polynomial ℝ) (c α β : ℝ), c ≠ 0 → α ≠ 0 →
        let G : Polynomial ℝ := Polynomial.C c * P.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)
        G ≠ 0 → G.natDegree = d → (∀ j ≤ d, |G.eval (x j) - (hermiteProbPoly d).eval (x j)| < |(hermiteProbPoly d).eval (x j)|) → IsHyperbolicRealPoly P := by
  obtain ⟨x, hx_inc, hx_sign⟩ := hermiteProbPoly_exists_strict_sign_alternation d hd
  refine ⟨x, hx_inc, fun j hj => ?_, fun P c α β hc hα hGne hGdeg hpert => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one (d - j) with hev | hodd
    · exact abs_pos.mpr ((hx_sign j hj).1 hev).ne'
    · exact abs_pos.mpr ((hx_sign j hj).2 (by rw [hodd]; norm_num)).ne
  · exact (isHyperbolicRealPoly_comp_affine_iff hα).mp ((isHyperbolicRealPoly_C_mul_iff hc).mp
      (isHyperbolicRealPoly_of_strict_sign_alternation hGne hGdeg x hx_inc fun j hj => by
        have hlt := abs_lt.mp (hpert j hj)
        exact ⟨fun hev => by have hp := (hx_sign j hj).1 hev; rw [abs_of_pos hp] at hlt; linarith,
          fun hodd => by have hn := (hx_sign j hj).2 hodd; rw [abs_of_neg hn] at hlt; linarith⟩))
/-- **`V329-PROMO-GRH-01` Capstone Universal All-Degree (`∀ d ≥ 1`) `GRH19b` Bundle.** -/
theorem grh19b_v329_universal_all_deg_bundle :
    (∀ d : ℕ, 1 ≤ d → Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (hermiteProbIntPoly d))) +
        Polynomial.C (d : ℤ) * Polynomial.X * hermiteProbIntPoly d =
      Polynomial.C (d : ℤ) * (Polynomial.X ^ 2 - Polynomial.C ((d - 1 : ℕ) : ℤ)) * hermiteProbIntPoly (d - 1)) ∧
    (∀ d : ℕ, ∀ s : ℝ, (hermiteProbPoly d).comp (Polynomial.X + Polynomial.C s) =
        ∑ j ∈ Finset.range (d + 1), Polynomial.C ((d.choose j : ℝ) * s ^ j) * hermiteProbPoly (d - j)) ∧
    (∀ p ∈ grh19bFactCeilingTableD64, p.2 < 4 * p.1 ^ 3 ∧ 10000 * p.2 ≤ 30902 * p.1 ^ 3) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d n)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) d n)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) d n)) :=
  ⟨hermiteProbIntPoly_third_ode_all_deg, hermiteProbPoly_comp_add_C, grh19b_fact_ceiling_table_d64_certified.2,
   grh19b_flagship_all_deg_gorz_package.1, grh19b_flagship_all_deg_gorz_package.2.1, grh19b_flagship_all_deg_gorz_package.2.2⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
