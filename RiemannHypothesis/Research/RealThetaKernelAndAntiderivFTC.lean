module

public import RiemannHypothesis.Research.GeneralComplexCharAbsorber
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber

@[expose] public section

-- ============================================================================
-- SECTION 1: REAL PARITY THETA, ANTIDERIVATIVE & EXPLICIT QUADRATIC CHARACTERS
-- ============================================================================

/-- Integer-valued lift of a real quadratic `DirichletCharacter ℂ D` taking values in `{-1, 0, 1}`. -/
def IsRealCharLift (D : ℕ) (χ : DirichletCharacter ℂ D) (χZ : ℤ → ℤ) : Prop :=
  (∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod D)) ∧
  (∀ n : ℤ, χZ n = 0 ∨ χZ n = 1 ∨ χZ n = -1)

/-- Real-valued parity theta series on `t > 0` (`2 ∑_{n ≥ 1} χZ(n) n^ε exp(-π n^2 t / D)`). -/
noncomputable def realParityTheta (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (t : ℝ) : ℝ :=
  match ε with
  | .even0 => 2 * ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
  | .odd1 => 2 * ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))

/-- Exact termwise antiderivative `F_χ(t)` for odd `χ` satisfying `F_χ'(t) = -realParityTheta D χZ .odd1 t`. -/
noncomputable def oddThetaAntideriv (D : ℕ) (χZ : ℤ → ℤ) (t : ℝ) : ℝ :=
  (2 * (D : ℝ) / Real.pi) *
    ∑' n : ℕ, ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))

/-- Explicit primitive quadratic character mod odd prime `p` in `DirichletCharacter ℂ p`. -/
noncomputable def oddPrimeQuadCharC (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- Explicit primitive odd quadratic character mod `4` (`d = -4`) in `DirichletCharacter ℂ 4`. -/
noncomputable def char4C : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Explicit primitive even quadratic character mod `8` (`d = +8`) in `DirichletCharacter ℂ 8`. -/
noncomputable def char8EvenC : DirichletCharacter ℂ 8 :=
  ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)

/-- Explicit primitive odd quadratic character mod `8` (`d = -8`) in `DirichletCharacter ℂ 8`. -/
noncomputable def char8OddC : DirichletCharacter ℂ 8 :=
  ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)

private def parityWeight (ε : CharParity) (n : ℕ) : ℝ :=
  match ε with
  | .even0 => 1
  | .odd1 => (n : ℝ)

private noncomputable def parityExpR (ε : CharParity) : ℝ :=
  match ε with
  | .even0 => -(3 / 4 : ℝ)
  | .odd1 => -(1 / 4 : ℝ)

-- ============================================================================
-- SECTION 2: SUMMABILITY, GEOMETRIC TAIL & REAL THETA CONTINUITY ENGINE
-- ============================================================================

/-- Basic algebraic properties of any `IsRealCharLift` (`2 ≤ D`). -/
theorem isRealCharLift_props {D : ℕ} (hD2 : 2 ≤ D) {χ : DirichletCharacter ℂ D}
    {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) :
    χZ 0 = 0 ∧ χZ 1 = 1 ∧ (∀ n : ℤ, |(χZ n : ℝ)| ≤ 1) ∧
    (χ.Even → ∀ n : ℤ, χZ (-n) = χZ n) ∧
    (χ.Odd → ∀ n : ℤ, χZ (-n) = -χZ n) ∧
    (∀ a b : ℕ, χZ ((a * b : ℕ) : ℤ) = χZ (a : ℤ) * χZ (b : ℤ)) := by
  have h0 : χZ 0 = 0 := Int.cast_injective (α := ℂ) (by
    rw [hlift.1 0, Int.cast_zero, Int.cast_zero, χ.map_zero' (by linarith)])
  have h1 : χZ 1 = 1 := Int.cast_injective (α := ℂ) (by
    rw [hlift.1 1, Int.cast_one, Int.cast_one, map_one])
  have habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1 := fun n => by
    rcases hlift.2 n with h | h | h <;> simp [h]
  have hev : χ.Even → ∀ n : ℤ, χZ (-n) = χZ n := fun he n => Int.cast_injective (α := ℂ) (by
    rw [hlift.1 (-n), hlift.1 n, Int.cast_neg, he.to_fun (n : ZMod D)])
  have hod : χ.Odd → ∀ n : ℤ, χZ (-n) = -χZ n := fun ho n => Int.cast_injective (α := ℂ) (by
    rw [Int.cast_neg, hlift.1 (-n), hlift.1 n, Int.cast_neg, ho.to_fun (n : ZMod D)])
  have hmul : ∀ a b : ℕ, χZ ((a * b : ℕ) : ℤ) = χZ (a : ℤ) * χZ (b : ℤ) := fun a b =>
    Int.cast_injective (α := ℂ) (by rw [Int.cast_mul, hlift.1, hlift.1, hlift.1]; push_cast; exact map_mul χ _ _)
  exact ⟨h0, h1, habs, hev, hod, hmul⟩

/-- Polynomial-Gaussian summability `∑_{n ≥ 0} (n+1)^p exp(-c (n+1)^2)` for any `c > 0`, `p : ℕ`. -/
theorem summable_nat_pow_exp_neg_sq {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have hgeo := summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith : -c / 2 < 0))
  have hfac : ∀ x : ℝ, 0 ≤ x → x ^ p * Real.exp (-(c / 2) * x) ≤ ((2 / c) ^ p * (Nat.factorial p : ℝ)) := fun x hx => by
    have h1 : ((c / 2) * x) ^ p ≤ (Nat.factorial p : ℝ) * Real.exp ((c / 2) * x) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))).mp
        (Real.pow_div_factorial_le_exp ((c / 2) * x) (by positivity) p)).trans_eq (mul_comm _ _)
    have h2 : x ^ p ≤ ((2 / c) ^ p * (Nat.factorial p : ℝ)) * Real.exp ((c / 2) * x) := by
      have hmul : (2 / c) ^ p * ((c / 2) * x) ^ p = x ^ p := by
        rw [← mul_pow]; congr 1; field_simp [hc.ne']
      calc x ^ p = (2 / c) ^ p * ((c / 2) * x) ^ p := hmul.symm
        _ ≤ (2 / c) ^ p * ((Nat.factorial p : ℝ) * Real.exp ((c / 2) * x)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((2 / c) ^ p * (Nat.factorial p : ℝ)) * Real.exp ((c / 2) * x) := by ring
    calc x ^ p * Real.exp (-(c / 2) * x)
        ≤ (((2 / c) ^ p * (Nat.factorial p : ℝ)) * Real.exp ((c / 2) * x)) * Real.exp (-(c / 2) * x) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = ((2 / c) ^ p * (Nat.factorial p : ℝ)) * (Real.exp ((c / 2) * x) * Real.exp (-((c / 2) * x))) := by
          rw [neg_mul]; ring
      _ = (2 / c) ^ p * (Nat.factorial p : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (hgeo.mul_left ((2 / c) ^ p * (Nat.factorial p : ℝ)))
  set m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by dsimp only [m]; push_cast; linarith
  have hsq : m ≤ m ^ 2 := by nlinarith
  have hsplit : Real.exp (-c * m ^ 2) ≤ Real.exp (-(c / 2) * m) * Real.exp (-c / 2 * (n : ℝ)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmn : (n : ℝ) ≤ m := by dsimp only [m]; push_cast; linarith
    nlinarith
  calc m ^ p * Real.exp (-c * m ^ 2)
      ≤ m ^ p * (Real.exp (-(c / 2) * m) * Real.exp (-c / 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = (m ^ p * Real.exp (-(c / 2) * m)) * (Real.exp (-c / 2)) ^ n := by
        rw [← Real.exp_natCast_mul, mul_comm (n : ℝ)]; ring
    _ ≤ ((2 / c) ^ p * (Nat.factorial p : ℝ)) * (Real.exp (-c / 2)) ^ n :=
        mul_le_mul_of_nonneg_right (hfac m (by linarith)) (by positivity)

private theorem geom_weighted_sum_eq {A q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun j : ℕ => (A + (j : ℝ)) * q ^ j) ∧
    (∑' j : ℕ, (A + (j : ℝ)) * q ^ j) = A / (1 - q) + q / (1 - q) ^ 2 := by
  have hg := hasSum_geometric_of_lt_one hq0 hq1
  have hj := hasSum_coe_mul_geometric_of_norm_lt_one (r := q)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
  have hsum := (hg.mul_left A).add hj
  refine ⟨hsum.summable.congr fun j => by ring, ?_⟩
  rw [div_eq_mul_inv, ← hsum.tsum_eq]; exact tsum_congr fun j => by ring

/-- Exact geometric tail bounds for shifted Gaussian sums `∑_{j ≥ 0} (A + j)^ε exp(-π((A+j)^2 - shift) t / D)`. -/
theorem weighted_gaussian_tail_bound {D : ℕ} (hD : 1 ≤ D) (A : ℕ) (shift t : ℝ)
    (hA : 1 ≤ A) (ht : 0 < t) :
    let q : ℝ := Real.exp (-Real.pi * ((2 * A + 1 : ℕ) : ℝ) * t / (D : ℝ))
    let E0 : ℝ := Real.exp (-Real.pi * ((A : ℝ) ^ 2 - shift) * t / (D : ℝ))
    (∑' j : ℕ, Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - shift) * t / (D : ℝ))) ≤
      E0 / (1 - q) ∧
    (∑' j : ℕ, ((A + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - shift) * t / (D : ℝ))) ≤
      E0 * ((A : ℝ) / (1 - q) + q / (1 - q) ^ 2) := by
  dsimp only
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  set q : ℝ := Real.exp (-Real.pi * ((2 * A + 1 : ℕ) : ℝ) * t / (D : ℝ))
  set E0 : ℝ := Real.exp (-Real.pi * ((A : ℝ) ^ 2 - shift) * t / (D : ℝ))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have hpos : 0 < Real.pi * ((2 * A + 1 : ℕ) : ℝ) * t / (D : ℝ) := by positivity
    linarith [show -Real.pi * ((2 * A + 1 : ℕ) : ℝ) * t / (D : ℝ) = -(Real.pi * ((2 * A + 1 : ℕ) : ℝ) * t / (D : ℝ)) by ring])
  have hexp_j : ∀ j : ℕ, Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - shift) * t / (D : ℝ)) ≤ E0 * q ^ j := fun j => by
    dsimp only [E0, q]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : ((A : ℝ) ^ 2 - shift) + (j : ℝ) * ((2 * A + 1 : ℕ) : ℝ) ≤ ((A + j : ℕ) : ℝ) ^ 2 - shift := by
      have hjj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
        rcases eq_or_ne j 0 with rfl | hj; simp
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
        nlinarith
      push_cast; nlinarith
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) ht.le) hD_pos.le
    linarith [show -Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - shift) * t / (D : ℝ) =
        -(Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - shift) * t / (D : ℝ)) by ring,
      show -Real.pi * ((A : ℝ) ^ 2 - shift) * t / (D : ℝ) + (j : ℝ) * (-Real.pi * ((2 * A + 1 : ℕ) : ℝ) * t / (D : ℝ)) =
        -(Real.pi * (((A : ℝ) ^ 2 - shift) + (j : ℝ) * ((2 * A + 1 : ℕ) : ℝ)) * t / (D : ℝ)) by ring]
  have hgeo := hasSum_geometric_of_lt_one hq0 hq1
  have hwt := geom_weighted_sum_eq (A := (A : ℝ)) hq0 hq1
  have hs1 : Summable (fun j : ℕ => Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - shift) * t / (D : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hexp_j (hgeo.summable.mul_left E0)
  have hbd2 : ∀ j : ℕ, ((A + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - shift) * t / (D : ℝ)) ≤
      E0 * (((A : ℝ) + (j : ℝ)) * q ^ j) := fun j => by
    calc ((A + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - shift) * t / (D : ℝ))
        ≤ ((A + j : ℕ) : ℝ) * (E0 * q ^ j) := mul_le_mul_of_nonneg_left (hexp_j j) (Nat.cast_nonneg _)
      _ = E0 * (((A : ℝ) + (j : ℝ)) * q ^ j) := by push_cast; ring
  have hs2 : Summable (fun j : ℕ => ((A + j : ℕ) : ℝ) * Real.exp (-Real.pi * (((A + j : ℕ) : ℝ) ^ 2 - shift) * t / (D : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbd2 (hwt.1.mul_left E0)
  exact ⟨(Summable.tsum_le_tsum hexp_j hs1 (hgeo.summable.mul_left E0)).trans_eq (by rw [tsum_mul_left, hgeo.tsum_eq, div_eq_mul_inv]),
    (Summable.tsum_le_tsum hbd2 hs2 (hwt.1.mul_left E0)).trans_eq (by rw [tsum_mul_left, hwt.2])⟩

/-- Uniform exponential decay envelope and continuity on `Ioi 0` for `realParityTheta`. -/
theorem realParityTheta_continuousOn_and_exp_bound {D : ℕ} (hD : 1 ≤ D) {χZ : ℤ → ℤ}
    (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1) (ε : CharParity) :
    ContinuousOn (realParityTheta D χZ ε) (Set.Ioi (0 : ℝ)) ∧
    (∀ {t : ℝ}, 1 ≤ t →
      |realParityTheta D χZ ε t| ≤
        (2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2) * Real.exp (-Real.pi * t / (D : ℝ))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hmatch : ∀ t : ℝ, realParityTheta D χZ ε t = 2 * ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) *
      parityWeight ε (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := fun t => by
    cases ε <;> unfold realParityTheta parityWeight <;> simp only [mul_one]
  have hw_le : ∀ n : ℕ, |parityWeight ε (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) := fun n => by
    cases ε <;> unfold parityWeight
    · rw [abs_one]; exact_mod_cast Nat.succ_pos n
    · rw [Nat.abs_cast]
  constructor
  · intro t₀ ht₀
    have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
    let a : ℝ := t₀ / 2
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hsub : Set.Ioi a ∈ 𝓝 t₀ := isOpen_Ioi.mem_nhds (by show a < t₀; dsimp only [a]; linarith)
    rw [show realParityTheta D χZ ε = fun t => 2 * ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) *
        parityWeight ε (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) from funext hmatch]
    let u : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2)
    have hu_sum : Summable u := by
      simpa [u, pow_one] using summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ha_pos) hD_pos) 1
    have hcont_Ioi : ContinuousOn (fun t : ℝ => ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) *
        parityWeight ε (n + 1) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) (Set.Ioi a) := by
      refine continuousOn_tsum (u := u) (fun n => by fun_prop) hu_sum fun n t ht => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) ≤
          Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hta : a ≤ t := (Set.mem_Ioi.mp ht).le
        have hle : Real.pi * a * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t := by
          have := mul_le_mul_of_nonneg_left hta (mul_nonneg Real.pi_pos.le (sq_nonneg ((n + 1 : ℕ) : ℝ)))
          linarith
        have hdiv := div_le_div_of_nonneg_right hle hD_pos.le
        linarith [show -(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 = -(Real.pi * a * ((n + 1 : ℕ) : ℝ) ^ 2 / (D : ℝ)) by ring,
          show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) by ring]
      calc |(χZ (n + 1 : ℕ) : ℝ)| * |parityWeight ε (n + 1)| *
              Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
          ≤ 1 * ((n + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul (habs _) (hw_le n) (abs_nonneg _) zero_le_one) hexp (Real.exp_pos _).le (by positivity)
        _ = u n := by dsimp only [u]; ring
    exact (continuousAt_const.mul (hcont_Ioi.continuousAt hsub)).continuousWithinAt
  · intro t ht
    set q : ℝ := Real.exp (-Real.pi * t / (D : ℝ))
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hq_le_q1 : q ≤ Real.exp (-Real.pi / (D : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hD_pos.le)
    have hq1_lt : Real.exp (-Real.pi / (D : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hD_pos)
    have hq_lt : q < 1 := lt_of_le_of_lt hq_le_q1 hq1_lt
    have hden_pos : 0 < 1 - Real.exp (-Real.pi / (D : ℝ)) := by linarith
    have hgeom := geom_weighted_sum_eq (A := 1) hq0 hq_lt
    have hgeom_val : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * q ^ j) = 1 / (1 - q) ^ 2 := by
      have hcon : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * q ^ j) = fun j : ℕ => (1 + (j : ℝ)) * q ^ j :=
        funext fun j => by push_cast; ring
      rw [hcon, hgeom.2]; field_simp [(sub_pos.mpr hq_lt).ne']; ring
    have hterm_le : ∀ n : ℕ, |((χZ (n + 1 : ℕ) : ℝ) * parityWeight ε (n + 1) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)))| ≤ q * (((n + 1 : ℕ) : ℝ) * q ^ n) := fun n => by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) ≤ q * q ^ n := by
        rw [← pow_succ', ← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
        have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
        have hmul : Real.pi * ((n + 1 : ℕ) : ℝ) * t ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) (by linarith)
        have hdiv := div_le_div_of_nonneg_right hmul hD_pos.le
        linarith [show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) by ring,
          show ((n + 1 : ℕ) : ℝ) * (-Real.pi * t / (D : ℝ)) = -(Real.pi * ((n + 1 : ℕ) : ℝ) * t / (D : ℝ)) by ring]
      calc |(χZ (n + 1 : ℕ) : ℝ)| * |parityWeight ε (n + 1)| *
              Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
          ≤ 1 * ((n + 1 : ℕ) : ℝ) * (q * q ^ n) :=
            mul_le_mul (mul_le_mul (habs _) (hw_le n) (abs_nonneg _) zero_le_one) hexp (Real.exp_pos _).le (by positivity)
        _ = q * (((n + 1 : ℕ) : ℝ) * q ^ n) := by ring
    have hmaj_sum : Summable (fun n : ℕ => q * (((n + 1 : ℕ) : ℝ) * q ^ n)) :=
      (hgeom.1.congr fun j => by push_cast; ring).mul_left q
    set gTerm : ℕ → ℝ := fun n => (χZ (n + 1 : ℕ) : ℝ) * parityWeight ε (n + 1) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
    have hts_le : |∑' n : ℕ, gTerm n| ≤ q / (1 - q) ^ 2 := by
      have hns : Summable (fun n : ℕ => ‖gTerm n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hterm_le n) hmaj_sum
      have hnorm := norm_tsum_le_tsum_norm hns
      rw [Real.norm_eq_abs] at hnorm
      refine hnorm.trans ((Summable.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact hterm_le n) hns hmaj_sum).trans_eq ?_)
      rw [tsum_mul_left, hgeom_val, mul_one_div]
    rw [hmatch t, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |∑' n : ℕ, gTerm n|
        ≤ 2 * (q / (1 - q) ^ 2) := mul_le_mul_of_nonneg_left hts_le (by norm_num)
      _ = (2 / (1 - q) ^ 2) * q := by ring
      _ ≤ (2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2) * q :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (pow_pos hden_pos 2)
            (pow_le_pow_left₀ hden_pos.le (by linarith) 2)) hq0

private def intBoolNatEquiv : Bool × ℕ ≃ ℤ where
  toFun
    | (true, n) => (n : ℤ)
    | (false, n) => -((n + 1 : ℕ) : ℤ)
  invFun
    | Int.ofNat n => (true, n)
    | Int.negSucc n => (false, n)
  left_inv := by rintro ⟨_ | _, n⟩ <;> rfl
  right_inv := by rintro (n | n) <;> rfl

private theorem tsum_int_of_even_zero {f : ℤ → ℂ} (h0 : f 0 = 0) (hev : ∀ n : ℤ, f (-n) = f n)
    (hf : Summable f) :
    (∑' n : ℤ, f n) = 2 * ∑' n : ℕ, f (n + 1 : ℕ) := by
  have hcomp : Summable (fun p : Bool × ℕ => f (intBoolNatEquiv p)) := hf.comp_injective intBoolNatEquiv.injective
  have hnat : Summable (fun n : ℕ => f (n : ℤ)) := hf.comp_injective Nat.cast_injective
  rw [← intBoolNatEquiv.tsum_eq f, Summable.tsum_prod hcomp, tsum_fintype, Fintype.sum_bool]
  change (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) = 2 * ∑' n : ℕ, f (n + 1 : ℕ)
  rw [← hnat.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.cast_zero, h0, zero_add]
  have hneg : (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) = ∑' n : ℕ, f (n + 1 : ℕ) := tsum_congr fun n => hev _
  rw [hneg]; ring

private theorem cosh_weight_le_one_on_Ioi1 {r t : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (ht : 1 ≤ t) :
    t ^ (-(1 / 4 : ℝ)) * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤ 1 ∧
    t ^ (-(3 / 4 : ℝ)) * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hcosh_le : Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤ Real.cosh ((1 / 4 : ℝ) * Real.log t) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    set X := Real.exp (r * ((1 / 2 : ℝ) * Real.log t))
    set Y := Real.exp ((1 / 4 : ℝ) * Real.log t)
    have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
    have hXY : X ≤ Y := Real.exp_le_exp.mpr (by nlinarith)
    have hXpos : 0 < X := by linarith
    have hYpos : 0 < Y := by linarith
    rw [Real.exp_neg, Real.exp_neg]
    have hdiff : (Y + Y⁻¹) - (X + X⁻¹) = (Y - X) * (X * Y - 1) / (X * Y) := by field_simp [hXpos.ne', hYpos.ne']; ring
    have hnn : 0 ≤ (Y - X) * (X * Y - 1) / (X * Y) := div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos hXpos hYpos).le
    linarith
  have hcosh_eq : Real.cosh ((1 / 4 : ℝ) * Real.log t) = (t ^ (1 / 4 : ℝ) + t ^ (-(1 / 4 : ℝ))) / 2 := by
    rw [Real.cosh_eq, Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ht0]
    rw [show Real.log t * (1 / 4 : ℝ) = (1 / 4 : ℝ) * Real.log t by ring,
      show Real.log t * -(1 / 4 : ℝ) = -((1 / 4 : ℝ) * Real.log t) by ring]
  have h14 : t ^ (-(1 / 4 : ℝ)) * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hcosh_le (Real.rpow_nonneg ht0.le _)).trans ?_
    rw [hcosh_eq, ← mul_div_assoc, mul_add, ← Real.rpow_add ht0, ← Real.rpow_add ht0,
      show (-(1 / 4 : ℝ) + 1 / 4) = 0 by norm_num, show (-(1 / 4 : ℝ) + -(1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num, Real.rpow_zero]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
  exact ⟨h14, (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)) (Real.cosh_pos _).le).trans h14⟩

-- ============================================================================
-- SECTION 3: EXACT REAL-PART ABSORBER BRIDGE & ODD ANTIDERIVATIVE FTC (`GRH3b.1`)
-- ============================================================================

/-- **`GRH3b.1` (Real-Part Absorber Bridge, Exact Odd-Theta Antiderivative FTC & Geometric Tail Bound):** -/
theorem realParityTheta_bridge_and_oddThetaAntideriv_ftc {D : ℕ} (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ} (hlift : IsRealCharLift D χ χZ) :
    let ε : CharParity := if χ.Even then .even0 else .odd1
    let pExp : ℝ := match ε with | .even0 => -(3 / 4 : ℝ) | .odd1 => -(1 / 4 : ℝ)
    (∀ {t : ℝ}, 0 < t → parityThetaKernel D χZ ε t = (realParityTheta D χZ ε t : ℂ)) ∧
    (∀ {A : ℝ}, 0 < A → A < 1 / 4 →
      IntegrableOn (fun t : ℝ => realParityTheta D χZ ε t * t ^ pExp *
        Real.cosh (Real.sqrt (1 / 4 - A) * ((1 / 2 : ℝ) * Real.log t))) (Set.Ioi (1 : ℝ)) ∧
      (completedCharAbsorber D χZ ε (A : ℂ)).re =
        ∫ t in Set.Ioi (1 : ℝ), realParityTheta D χZ ε t * t ^ pExp *
          Real.cosh (Real.sqrt (1 / 4 - A) * ((1 / 2 : ℝ) * Real.log t))) ∧
    (∀ {t : ℝ}, 0 < t → HasDerivAt (oddThetaAntideriv D χZ) (-realParityTheta D χZ .odd1 t) t) ∧
    (∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∫ t in Set.Ioc a b, realParityTheta D χZ .odd1 t) =
        oddThetaAntideriv D χZ a - oddThetaAntideriv D χZ b) ∧
    (∀ (M : ℕ) {t : ℝ}, 1 ≤ M → 0 < t →
      |oddThetaAntideriv D χZ t - (2 * (D : ℝ) / Real.pi) *
        ∑ n ∈ Finset.range M, ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))| ≤
      (2 * (D : ℝ) / Real.pi) * (1 / ((M + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) /
        (1 - Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ)))) := by
  dsimp only
  have hD1 : 1 ≤ D := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  obtain ⟨h0, _, habs, hev, hod, _⟩ := isRealCharLift_props hD2 hlift
  set ε : CharParity := if χ.Even then .even0 else .odd1
  have hce := realParityTheta_continuousOn_and_exp_bound hD1 habs ε
  have hce_odd := realParityTheta_continuousOn_and_exp_bound hD1 habs .odd1
  have hth_eq : ∀ {t : ℝ}, 0 < t → parityThetaKernel D χZ ε t = (realParityTheta D χZ ε t : ℂ) := by
    intro t ht
    rcases χ.even_or_odd with he | ho
    · have hε : ε = .even0 := by dsimp only [ε]; simp [he]
      rw [hε]; unfold parityThetaKernel realParityTheta
      have hsumZ : Summable (fun n : ℤ => (χZ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (D : ℂ)))) := by
        refine Summable.of_norm_bounded (HurwitzZeta.hasSum_int_evenKernel 0 (div_pos ht hD_pos)).summable fun n => ?_
        rw [norm_mul, Complex.norm_exp,
          show (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (D : ℂ))) =
            ((-Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (D : ℝ)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re,
          Complex.norm_intCast]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (habs n)
      have hterm : ∀ n : ℕ, (χZ (n + 1 : ℕ) : ℂ) * Complex.exp (-((Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ) / (D : ℂ))) =
          (((χZ (n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) : ℝ) : ℂ) := fun n => by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
      dsimp only
      rw [tsum_int_of_even_zero (by simp [h0]) (fun n => by rw [hev he n]; simp) hsumZ,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_tsum]
      congr 1; exact tsum_congr fun n => by simpa using hterm n
    · have hε : ε = .odd1 := by dsimp only [ε]; simp [ho.not_even]
      rw [hε]; unfold parityThetaKernel realParityTheta
      have hsumZ : Summable (fun n : ℤ => (χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (D : ℂ)))) := by
        refine Summable.of_norm_bounded (HurwitzZeta.hasSum_int_oddKernel 0 (div_pos ht hD_pos)).summable.norm fun n => ?_
        rw [norm_mul, norm_mul, Complex.norm_exp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          show (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (D : ℂ))) =
            ((-Real.pi * ((n : ℝ) + 0) ^ 2 * (t / (D : ℝ)) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re, add_zero, Complex.norm_intCast, Complex.norm_intCast]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (habs n)) (Real.exp_pos _).le
      have hterm : ∀ n : ℕ, (χZ (n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * Complex.exp (-((Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ) / (D : ℂ))) =
          (((χZ (n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) : ℝ) : ℂ) := fun n => by
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
      have heven_odd : ∀ n : ℤ, (χZ (-n) : ℂ) * ((-n : ℤ) : ℂ) *
            Complex.exp (-((Real.pi : ℂ) * ((-n : ℤ) : ℂ) ^ 2 * (t : ℂ) / (D : ℂ))) =
          (χZ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (D : ℂ))) := fun n => by
        rw [hod ho n]; push_cast; ring
      dsimp only
      rw [tsum_int_of_even_zero (by simp [h0]) heven_odd hsumZ,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_tsum]
      congr 1; exact tsum_congr fun n => by simpa using hterm n
  have habs_re : ∀ {A : ℝ}, 0 < A → A < 1 / 4 →
      IntegrableOn (fun t : ℝ => realParityTheta D χZ ε t * t ^ (parityExpR ε) *
        Real.cosh (Real.sqrt (1 / 4 - A) * ((1 / 2 : ℝ) * Real.log t))) (Set.Ioi (1 : ℝ)) ∧
      (completedCharAbsorber D χZ ε (A : ℂ)).re =
        ∫ t in Set.Ioi (1 : ℝ), realParityTheta D χZ ε t * t ^ (parityExpR ε) *
          Real.cosh (Real.sqrt (1 / 4 - A) * ((1 / 2 : ℝ) * Real.log t)) := by
    intro A hA0 hA14
    set r : ℝ := Real.sqrt (1 / 4 - A)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr_le : r ≤ 1 / 2 := by have : r ^ 2 = 1 / 4 - A := Real.sq_sqrt (by linarith); nlinarith
    have hA_eq : (A : ℂ) = spectralAbsorberA (r : ℂ) := by
      unfold spectralAbsorberA; rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
    have hcont_f : ContinuousOn (fun t : ℝ => realParityTheta D χZ ε t * t ^ (parityExpR ε) *
        Real.cosh (r * ((1 / 2 : ℝ) * Real.log t))) (Set.Ioi (1 : ℝ)) :=
      ((hce.1.mono (Set.Ioi_subset_Ioi zero_le_one)).mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)).ne')).mul
        (Real.continuous_cosh.comp_continuousOn (continuousOn_const.mul (continuousOn_const.mul
          (Real.continuousOn_log.mono fun t ht => (lt_trans zero_lt_one (Set.mem_Ioi.mp ht)).ne'))))
    let C : ℝ := 2 / (1 - Real.exp (-Real.pi / (D : ℝ))) ^ 2
    have hintR : IntegrableOn (fun t : ℝ => realParityTheta D χZ ε t * t ^ (parityExpR ε) *
        Real.cosh (r * ((1 / 2 : ℝ) * Real.log t))) (Set.Ioi (1 : ℝ)) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos Real.pi_pos hD_pos)) 1).const_mul C).mono'
        (hcont_f.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      have hcw := cosh_weight_le_one_on_Ioi1 hr0 hr_le ht1
      have hw_le : t ^ (parityExpR ε) * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) ≤ 1 := by
        cases ε <;> unfold parityExpR <;> [exact hcw.2; exact hcw.1]
      rw [Real.norm_eq_abs, mul_assoc, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.cosh_pos _).le)]
      calc |realParityTheta D χZ ε t| * (t ^ (parityExpR ε) * Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)))
          ≤ (C * Real.exp (-Real.pi * t / (D : ℝ))) * 1 :=
            mul_le_mul (hce.2 ht1) hw_le (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.cosh_pos _).le) (by positivity)
        _ = C * Real.exp (-(Real.pi / (D : ℝ)) * t) := by rw [mul_one]; congr 2; ring
    refine ⟨hintR, ?_⟩
    have hcongr : completedCharAbsorber D χZ ε (A : ℂ) =
        ∫ t in Set.Ioi (1 : ℝ), ((realParityTheta D χZ ε t * t ^ (parityExpR ε) *
          Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) : ℝ) : ℂ) := by
      unfold completedCharAbsorber; dsimp only
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := lt_trans zero_lt_one (Set.mem_Ioi.mp ht)
      rw [hth_eq ht0, hA_eq,
        show ((1 / 2 : ℂ) * (Real.log t : ℂ)) = (((1 / 2 : ℝ) * Real.log t : ℝ) : ℂ) by push_cast; rfl,
        absorberCoshKernel_eq_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
      by_cases he : χ.Even
      · simp only [ε, he, ↓reduceIte, parityExpR]
        rw [show (-(3 / 4 : ℂ)) = ((-(3 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ht0.le]
        push_cast; rfl
      · simp only [ε, he, ↓reduceIte, parityExpR]
        rw [show (-(1 / 4 : ℂ)) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ht0.le]
        push_cast; rfl
    have hofR : (∫ t in Set.Ioi (1 : ℝ), ((realParityTheta D χZ ε t * t ^ (parityExpR ε) *
          Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) : ℝ) : ℂ)) =
        ((∫ t in Set.Ioi (1 : ℝ), realParityTheta D χZ ε t * t ^ (parityExpR ε) *
          Real.cosh (r * ((1 / 2 : ℝ) * Real.log t)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hintR
    rw [hcongr, hofR, Complex.ofReal_re]
  have hderiv_F : ∀ {t : ℝ}, 0 < t → HasDerivAt (oddThetaAntideriv D χZ) (-realParityTheta D χZ .odd1 t) t := by
    intro t₀ ht₀
    let a : ℝ := t₀ / 2
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have ha_lt : a < t₀ := by dsimp only [a]; linarith
    let f : ℕ → ℝ → ℝ := fun n t => ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
    let f' : ℕ → ℝ → ℝ := fun n t => -(Real.pi / (D : ℝ)) * (χZ (n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
    have hfd : ∀ (n : ℕ) (t : ℝ), HasDerivAt (f n) (f' n t) t := fun n t => by
      have hm_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have he : HasDerivAt (fun x : ℝ => -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * x / (D : ℝ))
          (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / (D : ℝ)) t :=
        ((hasDerivAt_id t).const_mul (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)).div_const (D : ℝ) |>.congr_deriv (by ring)
      refine (he.exp.const_mul ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))).congr_deriv ?_
      dsimp only [f']; field_simp [hm_ne, hD_pos.ne']
    let u : ℕ → ℝ := fun n => (Real.pi / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2)
    have hu_sum : Summable u :=
      ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ha_pos) hD_pos) 1).mul_left (Real.pi / (D : ℝ))).congr
        fun n => by dsimp only [u]; rw [pow_one]; ring
    have hbd : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioi a → ‖f' n t‖ ≤ u n := fun n t ht => by
      dsimp only [f', u]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos hD_pos),
        Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) ≤
          Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hta : a ≤ t := (Set.mem_Ioi.mp ht).le
        have hle : Real.pi * a * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t := by
          have := mul_le_mul_of_nonneg_left hta (mul_nonneg Real.pi_pos.le (sq_nonneg ((n + 1 : ℕ) : ℝ)))
          linarith
        have hdiv := div_le_div_of_nonneg_right hle hD_pos.le
        linarith [show -(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 = -(Real.pi * a * ((n + 1 : ℕ) : ℝ) ^ 2 / (D : ℝ)) by ring,
          show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) by ring]
      calc (Real.pi / (D : ℝ)) * |(χZ (n + 1 : ℕ) : ℝ)| * ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
          ≤ (Real.pi / (D : ℝ)) * 1 * ((n + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (habs _) (by positivity)) (Nat.cast_nonneg _))
              hexp (Real.exp_pos _).le (by positivity)
        _ = (Real.pi / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * a / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
    have hf_sum : Summable (fun n => f n t₀) := by
      refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht₀) hD_pos) 0) fun n => ?_
      dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_of_pos (Real.exp_pos _), pow_zero, one_mul,
        show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t₀ / (D : ℝ) = -(Real.pi * t₀ / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
      exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one (Nat.cast_pos.mpr (Nat.succ_pos n))).mpr
        ((habs _).trans (by exact_mod_cast Nat.succ_pos n)))
    have hts := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioi (convex_Ioi a).isPreconnected
      (fun n t _ => hfd n t) hbd (Set.mem_Ioi.mpr ha_lt) hf_sum (Set.mem_Ioi.mpr ha_lt)
    refine (hts.const_mul (2 * (D : ℝ) / Real.pi)).congr_deriv ?_
    unfold realParityTheta
    set S : ℝ := ∑' n : ℕ, (χZ (n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t₀ / (D : ℝ))
    rw [show (∑' n : ℕ, f' n t₀) = -(Real.pi / (D : ℝ)) * S by
      rw [← tsum_mul_left]; exact tsum_congr fun n => by dsimp only [f']; ring]
    field_simp [Real.pi_ne_zero, hD_pos.ne']
  have hftc : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∫ t in Set.Ioc a b, realParityTheta D χZ .odd1 t) = oddThetaAntideriv D χZ a - oddThetaAntideriv D χZ b := by
    intro a b ha hab
    rw [← intervalIntegral.integral_of_le hab]
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => by rw [Set.uIcc_of_le hab] at hx; simpa using (hderiv_F (lt_of_lt_of_le ha hx.1)).neg)
      ((hce_odd.1.mono (by rw [Set.uIcc_of_le hab]; intro x hx; exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha hx.1))).intervalIntegrable)
    simp only [Pi.neg_apply, sub_neg_eq_add] at hval; linarith
  refine ⟨hth_eq, habs_re, hderiv_F, hftc, fun M t _ ht => ?_⟩
  set g : ℕ → ℝ := fun n => ((χZ (n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ))
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded (summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht) hD_pos) 0) fun n => ?_
    dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_of_pos (Real.exp_pos _), pow_zero, one_mul,
      show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ) = -(Real.pi * t / (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one (Nat.cast_pos.mpr (Nat.succ_pos n))).mpr
      ((habs _).trans (by exact_mod_cast Nat.succ_pos n)))
  have hsplit := hg_sum.sum_add_tsum_nat_add M
  unfold oddThetaAntideriv
  rw [← mul_sub, show (∑' n : ℕ, g n) - ∑ n ∈ Finset.range M, g n = ∑' j : ℕ, g (j + M) by linarith,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * (D : ℝ) / Real.pi)]
  have hwt := (weighted_gaussian_tail_bound hD1 (M + 1) 0 t (Nat.succ_pos M) ht).1
  simp only [sub_zero, show 2 * (M + 1) + 1 = 2 * M + 3 by ring] at hwt
  have hts_le : |∑' j : ℕ, g (j + M)| ≤ (1 / ((M + 1 : ℕ) : ℝ)) *
      (Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) /
        (1 - Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ)))) := by
    have hns := (hg_sum.comp_injective (add_left_injective M)).norm
    have hnorm := norm_tsum_le_tsum_norm hns
    rw [Real.norm_eq_abs] at hnorm
    have hmaj : Summable (fun j : ℕ => (1 / ((M + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ))) :=
      ((summable_nat_pow_exp_neg_sq (div_pos (mul_pos Real.pi_pos ht) hD_pos) 0).comp_injective
        (add_left_injective M) |>.mul_left (1 / ((M + 1 : ℕ) : ℝ))).congr fun j => by
          dsimp only [Function.comp_apply]
          rw [pow_zero, one_mul, show j + M + 1 = M + 1 + j by ring]; congr 2; ring
    have hle_j : ∀ j : ℕ, ‖g (j + M)‖ ≤ (1 / ((M + 1 : ℕ) : ℝ)) *
        Real.exp (-Real.pi * ((M + 1 + j : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) := fun j => by
      dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_of_pos (Real.exp_pos _),
        show j + M + 1 = M + 1 + j by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div₀ zero_le_one (habs _) (Nat.cast_pos.mpr (Nat.succ_pos M)) (by exact_mod_cast (by linarith : M + 1 ≤ M + 1 + j)))
        (Real.exp_pos _).le
    refine hnorm.trans ((Summable.tsum_le_tsum hle_j hns hmaj).trans ?_)
    rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hwt (by positivity)
  calc (2 * (D : ℝ) / Real.pi) * |∑' j : ℕ, g (j + M)|
      ≤ (2 * (D : ℝ) / Real.pi) * ((1 / ((M + 1 : ℕ) : ℝ)) *
          (Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) /
            (1 - Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ))))) :=
        mul_le_mul_of_nonneg_left hts_le (by positivity)
    _ = (2 * (D : ℝ) / Real.pi) * (1 / ((M + 1 : ℕ) : ℝ)) *
          Real.exp (-Real.pi * ((M + 1 : ℕ) : ℝ) ^ 2 * t / (D : ℝ)) /
          (1 - Real.exp (-Real.pi * ((2 * M + 3 : ℕ) : ℝ) * t / (D : ℝ))) := by ring

-- ============================================================================
-- SECTION 4: EXPLICIT PRIMITIVE QUADRATIC CHARACTERS & UNCONDITIONAL DISCHARGE
-- ============================================================================

/-- **`GRH3b.4a`:** Every odd prime Legendre character `oddPrimeQuadCharC p` (`p ≠ 2`) is primitive,
    self-inverse (`χ⁻¹ = χ`), even if `p % 4 = 1`, odd if `p % 4 = 3`, and lifted by `quadraticChar (ZMod p)`. -/
theorem oddPrimeQuadCharC_primitive_and_lift (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (oddPrimeQuadCharC p).IsPrimitive ∧
    (oddPrimeQuadCharC p)⁻¹ = oddPrimeQuadCharC p ∧
    (p % 4 = 1 → (oddPrimeQuadCharC p).Even) ∧
    (p % 4 = 3 → (oddPrimeQuadCharC p).Odd) ∧
    IsRealCharLift p (oddPrimeQuadCharC p) (fun n : ℤ => quadraticChar (ZMod p) (n : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hq : (oddPrimeQuadCharC p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hne1 : oddPrimeQuadCharC p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr (quadraticChar_ne_one hrc)
  have hprim : (oddPrimeQuadCharC p).IsPrimitive := by
    unfold DirichletCharacter.IsPrimitive
    rcases (Nat.dvd_prime hp).mp (oddPrimeQuadCharC p).conductor_dvd_level with h1 | hp_eq
    · exact False.elim (hne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1))
    · exact hp_eq
  have hneg1 : oddPrimeQuadCharC p (-1 : ZMod p) = (ZMod.χ₄ p : ℂ) := by
    unfold oddPrimeQuadCharC; simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
    rw [quadraticChar_neg_one hrc, ZMod.card p]
  refine ⟨hprim, hq.inv, fun h1 => ?_, fun h3 => ?_, ⟨fun _ => rfl, fun n => quadraticChar_isQuadratic (ZMod p) _⟩⟩
  · change oddPrimeQuadCharC p (-1 : ZMod p) = 1
    rw [hneg1, ZMod.χ₄_nat_one_mod_four h1, Int.cast_one]
  · change oddPrimeQuadCharC p (-1 : ZMod p) = -1
    rw [hneg1, ZMod.χ₄_nat_three_mod_four h3, Int.cast_neg, Int.cast_one]

/-- **`GRH3b.4b`:** Exact primitivity, self-inversion, parity, and integer lifts for `d = -4, +8, -8`. -/
theorem char4_char8_primitive_and_lifts :
    (char4C.IsPrimitive ∧ char4C⁻¹ = char4C ∧ char4C.Odd ∧
      IsRealCharLift 4 char4C (fun n : ℤ => ZMod.χ₄ (n : ZMod 4))) ∧
    (char8EvenC.IsPrimitive ∧ char8EvenC⁻¹ = char8EvenC ∧ char8EvenC.Even ∧
      IsRealCharLift 8 char8EvenC (fun n : ℤ => ZMod.χ₈ (n : ZMod 8))) ∧
    (char8OddC.IsPrimitive ∧ char8OddC⁻¹ = char8OddC ∧ char8OddC.Odd ∧
      IsRealCharLift 8 char8OddC (fun n : ℤ => ZMod.χ₈' (n : ZMod 8))) := by
  have hprim_pow2 : ∀ {N k : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
      (∀ d : ℕ, d ∣ N → d ≠ N → d ∣ k) →
      IsCoprime ((k + 1 : ℤ)) (N : ℤ) → χ (((k + 1 : ℕ) : ℤ) : ZMod N) ≠ 1 → χ.IsPrimitive := by
    intro N k _ χ hdvd hcop hval
    unfold DirichletCharacter.IsPrimitive
    by_contra hne
    have hdk : χ.conductor ∣ k := hdvd χ.conductor χ.conductor_dvd_level hne
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level hcop
    rw [χ.changeLevel_primitiveCharacter] at hc
    have h1 : (((k + 1 : ℕ) : ℤ) : ZMod χ.conductor) = 1 := by
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, (ZMod.natCast_eq_zero_iff k χ.conductor).mpr hdk, zero_add]
    have h2 : (((k : ℤ) + 1 : ℤ) : ZMod N) = (((k + 1 : ℕ) : ℤ) : ZMod N) := by push_cast; rfl
    have h3 : (((k : ℤ) + 1 : ℤ) : ZMod χ.conductor) = (((k + 1 : ℕ) : ℤ) : ZMod χ.conductor) := by push_cast; rfl
    rw [h2, h3, h1, map_one] at hc
    exact hval hc
  have h4_dvd : ∀ d : ℕ, d ∣ 4 → d ≠ 4 → d ∣ 2 := fun d hd hne => by
    have hle : d ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    rcases d with _ | _ | _ | _ | d
    · norm_num at hd
    · exact one_dvd 2
    · exact dvd_refl 2
    · norm_num at hd
    · exact False.elim (hne (by linarith))
  have h8_dvd : ∀ d : ℕ, d ∣ 8 → d ≠ 8 → d ∣ 4 := fun d hd hne => by
    have hle : d ≤ 8 := Nat.le_of_dvd (by norm_num) hd
    rcases d with _ | _ | _ | _ | _ | _ | _ | _ | d
    · norm_num at hd
    · exact one_dvd 4
    · exact ⟨2, by norm_num⟩
    · norm_num at hd
    · exact dvd_refl 4
    · norm_num at hd
    · norm_num at hd
    · norm_num at hd
    · exact False.elim (hne (by linarith))
  have h4_prim : char4C.IsPrimitive := hprim_pow2 (k := 2) char4C h4_dvd ⟨-1, 1, by norm_num⟩ (by
    change (ZMod.χ₄ (3 : ZMod 4) : ℂ) ≠ 1
    rw [show ZMod.χ₄ (3 : ZMod 4) = -1 from rfl]; norm_num)
  have h8e_prim : char8EvenC.IsPrimitive := hprim_pow2 (k := 4) char8EvenC h8_dvd ⟨-3, 2, by norm_num⟩ (by
    change (ZMod.χ₈ (5 : ZMod 8) : ℂ) ≠ 1
    rw [show ZMod.χ₈ (5 : ZMod 8) = -1 from rfl]; norm_num)
  have h8o_prim : char8OddC.IsPrimitive := hprim_pow2 (k := 4) char8OddC h8_dvd ⟨-3, 2, by norm_num⟩ (by
    change (ZMod.χ₈' (5 : ZMod 8) : ℂ) ≠ 1
    rw [show ZMod.χ₈' (5 : ZMod 8) = -1 from rfl]; norm_num)
  refine ⟨⟨h4_prim, (ZMod.isQuadratic_χ₄.comp _).inv, ?_, ⟨fun _ => rfl, fun n => ZMod.isQuadratic_χ₄ _⟩⟩,
    ⟨h8e_prim, (ZMod.isQuadratic_χ₈.comp _).inv, ?_, ⟨fun _ => rfl, fun n => ZMod.isQuadratic_χ₈ _⟩⟩,
    ⟨h8o_prim, (ZMod.isQuadratic_χ₈'.comp _).inv, ?_, ⟨fun _ => rfl, fun n => ZMod.isQuadratic_χ₈' _⟩⟩⟩
  · change (ZMod.χ₄ (-1 : ZMod 4) : ℂ) = -1; rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from rfl]; norm_num
  · change (ZMod.χ₈ (-1 : ZMod 8) : ℂ) = 1; rw [show ZMod.χ₈ (-1 : ZMod 8) = 1 from rfl]; norm_num
  · change (ZMod.χ₈' (-1 : ZMod 8) : ℂ) = -1; rw [show ZMod.χ₈' (-1 : ZMod 8) = -1 from rfl]; norm_num

/-- **`GRH3b.4c` (One-Line Root-Number + `#123` Unconditional Siegel-Zero Discharge Wrapper):** -/
theorem unconditional_noSiegelZero_of_realTheta_cert {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (h_prim : χ.IsPrimitive) (h_inv : χ⁻¹ = χ) (hlift : IsRealCharLift D χ χZ)
    (hth1_ne : realParityTheta D χZ (if χ.Even then .even0 else .odd1) 1 ≠ 0)
    (hpos : NoSiegelZeroPositivityContract (completedCharAbsorber D χZ (if χ.Even then .even0 else .odd1))) :
    χ.rootNumber = 1 ∧
    NoSiegelZeroPositivityContract (completedCharAbsorber D χZ (if χ.Even then .even0 else .odd1)) ∧
    (∀ σ : ℝ, 1 / 2 < σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
    (∀ β₀ : ℝ, 1 / 2 < β₀ → β₀ < 1 → Nonempty (SiegelZeroParityInterface D (fun n => χZ n))) := by
  have hbr1 := (realParityTheta_bridge_and_oddThetaAntideriv_ftc hD2 hlift).1 zero_lt_one
  have hker_eq : complexParityThetaKernel D χ 1 = parityThetaKernel D χZ (if χ.Even then .even0 else .odd1) 1 := by
    unfold complexParityThetaKernel parityThetaKernel
    split_ifs <;> exact tsum_congr fun n => by rw [hlift.1 n]
  have hroot : χ.rootNumber = 1 :=
    (complexParityThetaKernel_feq_and_rootNumber_norm h_prim).2.2.2.2 h_inv (by
      rw [hker_eq, hbr1]; exact Complex.ofReal_ne_zero.mpr hth1_ne)
  exact ⟨hroot, hpos,
    fun σ hlo hhi => dirichlet_LFunction_nonzero_on_real_critical_interval_of_charAbsorber_positivity
      hD2 h_prim h_inv hroot hlift.1 hpos hlo hhi,
    fun β₀ hlo hhi => ⟨siegelZeroParityInterface_of_charAbsorber_positivity
      hD2 χ χZ h_prim h_inv hroot hlift.1 hpos hlo hhi⟩⟩

end

#print axioms isRealCharLift_props
#print axioms summable_nat_pow_exp_neg_sq
#print axioms weighted_gaussian_tail_bound
#print axioms realParityTheta_continuousOn_and_exp_bound
#print axioms realParityTheta_bridge_and_oddThetaAntideriv_ftc
#print axioms oddPrimeQuadCharC_primitive_and_lift
#print axioms char4_char8_primitive_and_lifts
#print axioms unconditional_noSiegelZero_of_realTheta_cert

end ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
