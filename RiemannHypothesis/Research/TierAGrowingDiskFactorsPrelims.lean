module

public import RiemannHypothesis.Research.TierARadiusAveragingPrelims
public import RiemannHypothesis.Research.Q3PersistentPairWitnessPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TierAGrowingDiskFactorsPrelims

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge MaloSchurInterlacingAndHigherTuranRow0Engine
open FallingWeightDiskEngine Q3PersistentPairWitnessPrelims

@[expose] public section

/-!
# Tier-A Left-Cone Factors & Falling-Jensen Scaling Preliminaries (`GRH59a`)

1. Left-cone linear & conjugate-pair quadratic factors (`linFactor`, `quadFactor`) with nonnegative
   coefficients and exact complex factorizations.
2. `nonrealDiskCount`, `nonrealClosedBallCount`, and `fallingJensenPoly G d` exact evaluation
   for all `G : ℝ[X]` (independent of `G.natDegree` vs `d`).
-/

/-- Real linear normalization factor `1 - X / r = 1 + (-r⁻¹) X` for `r < 0`. -/
noncomputable def linFactor (r : ℝ) : ℝ[X] :=
  1 + Polynomial.C (-r⁻¹) * Polynomial.X

/-- Real conjugate-pair quadratic factor `(1 - X / μ)(1 - X / conj μ)` for `μ ≠ 0`. -/
noncomputable def quadFactor (μ : ℂ) : ℝ[X] :=
  1 + Polynomial.C (-2 * μ.re / Complex.normSq μ) * Polynomial.X +
    Polynomial.C (Complex.normSq μ)⁻¹ * Polynomial.X ^ 2

/-- Number of nonreal complex roots of `P : ℝ[X]` in `ball 0 R`, counted with multiplicity. -/
noncomputable def nonrealDiskCount (P : ℝ[X]) (R : ℝ) : ℕ :=
  ((P.map Complex.ofRealHom).roots.filter (fun z : ℂ => z ∈ Metric.ball (0 : ℂ) R ∧ z.im ≠ 0)).card

/-- Number of nonreal complex roots of `P : ℝ[X]` in `closedBall 0 Y`, counted with multiplicity. -/
noncomputable def nonrealClosedBallCount (P : ℝ[X]) (Y : ℝ) : ℕ :=
  ((P.map Complex.ofRealHom).roots.filter (fun z : ℂ => z ∈ Metric.closedBall (0 : ℂ) Y ∧ z.im ≠ 0)).card

/-- Degree-`d` falling-weight Jensen polynomial `H_d[G](z) = ∑ G.coeff k * fallingWeight d k * z^k`. -/
noncomputable def fallingJensenPoly (G : ℝ[X]) (d : ℕ) : ℝ[X] :=
  (jensenPoly (taylorGamma G) d 0).comp (Polynomial.C ((d : ℝ)⁻¹) * Polynomial.X)

theorem linFactor_coeff_zero (r : ℝ) : (linFactor r).coeff 0 = 1 := by
  simp [linFactor]

theorem linFactor_coeff_nonneg {r : ℝ} (hr : r < 0) (k : ℕ) :
    0 ≤ (linFactor r).coeff k := by
  unfold linFactor
  rcases k with _ | _ | k
  · simp
  · simp [Polynomial.coeff_one]; linarith
  · simp [Polynomial.coeff_one]

theorem linFactor_eval_complex {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    ((linFactor r).map Complex.ofRealHom).eval z = 1 - z / (r : ℂ) := by
  unfold linFactor
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Complex.ofRealHom_eq_coe, Complex.ofReal_neg,
    Complex.ofReal_inv]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp [hrc]
  ring

theorem linFactor_roots_complex {r : ℝ} (hr : r ≠ 0) :
    ((linFactor r).map Complex.ofRealHom).roots = {(r : ℂ)} := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heq : (linFactor r).map Complex.ofRealHom =
      Polynomial.C (-(r : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (r : ℂ)) := by
    ext k
    rcases k with _ | _ | k
    · simp [linFactor, hrc]
    · simp [linFactor, Polynomial.coeff_one, Polynomial.coeff_X]
    · simp [linFactor, Polynomial.coeff_one, Polynomial.coeff_X]
  rw [heq, Polynomial.roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero hrc)), Polynomial.roots_X_sub_C]

theorem quadFactor_coeff_zero (μ : ℂ) : (quadFactor μ).coeff 0 = 1 := by
  simp [quadFactor]

theorem quadFactor_coeff_nonneg {μ : ℂ} (hcone : ‖μ‖ / 2 ≤ -μ.re) (k : ℕ) :
    0 ≤ (quadFactor μ).coeff k := by
  have hns : 0 ≤ Complex.normSq μ := Complex.normSq_nonneg μ
  have hre : 0 ≤ -μ.re := le_trans (by positivity) hcone
  unfold quadFactor
  rcases k with _ | _ | _ | k
  · simp
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    norm_num
    exact div_nonneg (by linarith) hns
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    norm_num
    exact hns
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    simp

private lemma quadFactor_map_eq {μ : ℂ} (hμ : μ ≠ 0) :
    (quadFactor μ).map Complex.ofRealHom =
      (1 - Polynomial.C μ⁻¹ * Polynomial.X) *
        (1 - Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X) := by
  have hconj_ne : starRingEnd ℂ μ ≠ 0 :=
    fun h0 => hμ (by have := congrArg (starRingEnd ℂ) h0; simpa using this)
  have hmul_conj : μ * starRingEnd ℂ μ = (Complex.normSq μ : ℂ) := Complex.mul_conj μ
  have hadd_conj : μ + starRingEnd ℂ μ = ((2 * μ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hnsC : (Complex.normSq μ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hμ).ne'
  have hinv_sum : μ⁻¹ + (starRingEnd ℂ μ)⁻¹ = ((2 * μ.re / Complex.normSq μ : ℝ) : ℂ) := by
    field_simp [hμ, hconj_ne]
    rw [add_comm, hadd_conj, hmul_conj]
    push_cast
    field_simp [hnsC]
  have hinv_prod : μ⁻¹ * (starRingEnd ℂ μ)⁻¹ = (((Complex.normSq μ)⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, hmul_conj, Complex.ofReal_inv]
  ext k
  rcases k with _ | _ | _ | k
  · simp [quadFactor]
  · simp only [Polynomial.coeff_map, quadFactor, Complex.ofRealHom_eq_coe, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
    have hc1 : ((1 - Polynomial.C μ⁻¹ * Polynomial.X) *
        (1 - Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X)).coeff 1 =
        -(μ⁻¹ + (starRingEnd ℂ μ)⁻¹) := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, Polynomial.coeff_sub,
        Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X]
      have hmulX : (Polynomial.C μ⁻¹ * Polynomial.X *
          (Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X)).coeff 1 = 0 := by
        have : Polynomial.C μ⁻¹ * Polynomial.X * (Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X) =
            Polynomial.C (μ⁻¹ * (starRingEnd ℂ μ)⁻¹) * Polynomial.X ^ 2 := by
          rw [Polynomial.C_mul]; ring
        rw [this, Polynomial.coeff_C_mul_X_pow]
        simp
      rw [hmulX]; simp; ring
    rw [hc1, hinv_sum]
    push_cast; ring
  · simp only [Polynomial.coeff_map, quadFactor, Complex.ofRealHom_eq_coe, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hc2 : ((1 - Polynomial.C μ⁻¹ * Polynomial.X) *
        (1 - Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X)).coeff 2 =
        μ⁻¹ * (starRingEnd ℂ μ)⁻¹ := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      have hmulX : (Polynomial.C μ⁻¹ * Polynomial.X * (Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X)).coeff 2 =
          μ⁻¹ * (starRingEnd ℂ μ)⁻¹ := by
        have : Polynomial.C μ⁻¹ * Polynomial.X * (Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X) =
            Polynomial.C (μ⁻¹ * (starRingEnd ℂ μ)⁻¹) * Polynomial.X ^ 2 := by
          rw [Polynomial.C_mul]; ring
        rw [this, Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte]
      rw [hmulX]
      simp
    rw [hc2, hinv_prod]
    simp
  · simp only [Polynomial.coeff_map, quadFactor, Complex.ofRealHom_eq_coe, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hdeg_le : ((1 - Polynomial.C μ⁻¹ * Polynomial.X) *
        (1 - Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (1 - Polynomial.C μ⁻¹ * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      have h2 : (1 - Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      linarith
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le (by lia : 2 < k + 3))]
    simp

theorem quadFactor_eval_complex {μ : ℂ} (hμ : μ ≠ 0) (z : ℂ) :
    ((quadFactor μ).map Complex.ofRealHom).eval z =
      (1 - z / μ) * (1 - z / starRingEnd ℂ μ) := by
  rw [quadFactor_map_eq hμ]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, div_eq_inv_mul]

theorem quadFactor_roots_complex {μ : ℂ} (hμ : μ ≠ 0) :
    ((quadFactor μ).map Complex.ofRealHom).roots = {μ, starRingEnd ℂ μ} := by
  have hconj_ne : starRingEnd ℂ μ ≠ 0 :=
    fun h0 => hμ (by have := congrArg (starRingEnd ℂ) h0; simpa using this)
  have h1 : (1 - Polynomial.C μ⁻¹ * Polynomial.X : ℂ[X]) =
      Polynomial.C (-μ⁻¹) * (Polynomial.X - Polynomial.C μ) := by
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hμ,
      show Polynomial.C (-1 : ℂ) = -1 from by simp,
      show Polynomial.C (-μ⁻¹) = -Polynomial.C μ⁻¹ from map_neg Polynomial.C μ⁻¹]; ring
  have h2 : (1 - Polynomial.C (starRingEnd ℂ μ)⁻¹ * Polynomial.X : ℂ[X]) =
      Polynomial.C (-(starRingEnd ℂ μ)⁻¹) * (Polynomial.X - Polynomial.C (starRingEnd ℂ μ)) := by
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hconj_ne,
      show Polynomial.C (-1 : ℂ) = -1 from by simp,
      show Polynomial.C (-(starRingEnd ℂ μ)⁻¹) = -Polynomial.C (starRingEnd ℂ μ)⁻¹ from
        map_neg Polynomial.C (starRingEnd ℂ μ)⁻¹]; ring
  rw [quadFactor_map_eq hμ, h1, h2]
  have ha0 : Polynomial.C (-μ⁻¹) * (Polynomial.X - Polynomial.C μ) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hμ))) (Polynomial.X_sub_C_ne_zero _)
  have hb0 : Polynomial.C (-(starRingEnd ℂ μ)⁻¹) * (Polynomial.X - Polynomial.C (starRingEnd ℂ μ)) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hconj_ne)))
      (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero ha0 hb0),
    Polynomial.roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero hμ)), Polynomial.roots_X_sub_C,
    Polynomial.roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero hconj_ne)), Polynomial.roots_X_sub_C]
  simp

theorem coeff_nonneg_mul {P Q : ℝ[X]} (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) :
    ∀ k, 0 ≤ (P * Q).coeff k := fun k => by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun xy _ => mul_nonneg (hP xy.1) (hQ xy.2)

theorem list_prod_coeff_nonneg {α : Type*} (l : List α) (f : α → ℝ[X])
    (hf : ∀ a ∈ l, ∀ k, 0 ≤ (f a).coeff k) (k : ℕ) :
    0 ≤ (l.map f).prod.coeff k := by
  induction l generalizing k with
  | nil => simp [Polynomial.coeff_one]; positivity
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons]
    exact coeff_nonneg_mul (hf a List.mem_cons_self)
      (fun m => ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) m) k

theorem list_prod_coeff_zero {α : Type*} (l : List α) (f : α → ℝ[X])
    (hf : ∀ a ∈ l, (f a).coeff 0 = 1) :
    (l.map f).prod.coeff 0 = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, Polynomial.mul_coeff_zero, hf a List.mem_cons_self,
      ih (fun b hb => hf b (List.mem_cons_of_mem a hb)), mul_one]

theorem eval_ge_one_of_coeff_nonneg {P : ℝ[X]} (hP : ∀ k, 0 ≤ P.coeff k)
    (hP0 : P.coeff 0 = 1) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ P.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  have h0_mem : 0 ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hsingle := Finset.single_le_sum (f := fun k => P.coeff k * x ^ k)
    (fun k _ => mul_nonneg (hP k) (pow_nonneg hx k)) h0_mem
  simpa [hP0] using hsingle

theorem eval_mono_of_coeff_nonneg {P : ℝ[X]} (hP : ∀ k, 0 ≤ P.coeff k)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : P.eval x ≤ P.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) (hP k)

/-- Exact evaluation identity relating `fallingJensenPoly G d` to the `fallingWeight d k` sum,
    valid for ALL `G : ℝ[X]` (even when `G.natDegree > d`) and `1 ≤ d`. -/
theorem fallingJensenPoly_eval_complex (G : ℝ[X]) {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    ((fallingJensenPoly G d).map Complex.ofRealHom).eval z =
      ∑ k ∈ Finset.range (G.natDegree + 1),
        (G.coeff k : ℂ) * (fallingWeight d k : ℂ) * z ^ k := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold fallingJensenPoly
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Complex.ofRealHom_eq_coe, Complex.ofReal_inv, Complex.ofReal_natCast,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  simp_rw [Complex.ofRealHom_eq_coe]
  set N : ℕ := max (jensenPoly (taylorGamma G) d 0).natDegree G.natDegree + 1
  have h1 : (∑ k ∈ Finset.range ((jensenPoly (taylorGamma G) d 0).natDegree + 1),
      ((jensenPoly (taylorGamma G) d 0).coeff k : ℂ) * ((d : ℂ)⁻¹ * z) ^ k) =
      ∑ k ∈ Finset.range N, ((jensenPoly (taylorGamma G) d 0).coeff k : ℂ) * ((d : ℂ)⁻¹ * z) ^ k := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) fun k _ hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.ofReal_zero, zero_mul]
  have h2 : (∑ k ∈ Finset.range (G.natDegree + 1),
      (G.coeff k : ℂ) * (fallingWeight d k : ℂ) * z ^ k) =
      ∑ k ∈ Finset.range N, (G.coeff k : ℂ) * (fallingWeight d k : ℂ) * z ^ k := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))) fun k _ hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hkd : k ≤ d
  · rw [jensenPoly_coeff]
    simp only [hkd, ↓reduceIte, zero_add]
    unfold taylorGamma fallingWeight
    have hdesc : (d.choose k * Nat.factorial k : ℕ) = Nat.descFactorial d k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hcast : ((d.choose k : ℂ) * (Nat.factorial k : ℂ)) = (Nat.descFactorial d k : ℂ) := by
      exact_mod_cast hdesc
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_pow,
      mul_pow, inv_pow]
    calc (d.choose k : ℂ) * ((Nat.factorial k : ℂ) * (G.coeff k : ℂ)) * (((d : ℂ) ^ k)⁻¹ * z ^ k)
        = ((d.choose k : ℂ) * (Nat.factorial k : ℂ)) * (G.coeff k : ℂ) * ((d : ℂ) ^ k)⁻¹ * z ^ k := by ring
      _ = (Nat.descFactorial d k : ℂ) * (G.coeff k : ℂ) * ((d : ℂ) ^ k)⁻¹ * z ^ k := by rw [hcast]
      _ = (G.coeff k : ℂ) * ((Nat.descFactorial d k : ℂ) / (d : ℂ) ^ k) * z ^ k := by ring
  · have hlt : d < k := Nat.lt_of_not_ge hkd
    have hdesc0 : Nat.descFactorial d k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    rw [jensenPoly_coeff]
    simp only [hkd, ↓reduceIte, fallingWeight, hdesc0]
    simp

theorem fallingJensenPoly_eval_real (G : ℝ[X]) {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    (fallingJensenPoly G d).eval x =
      ∑ k ∈ Finset.range (G.natDegree + 1), G.coeff k * fallingWeight d k * x ^ k := by
  have h := congrArg Complex.re (fallingJensenPoly_eval_complex G hd (x : ℂ))
  have h_lhs : ((fallingJensenPoly G d).map Complex.ofRealHom).eval (x : ℂ) =
      (((fallingJensenPoly G d).eval x : ℝ) : ℂ) := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) (fallingJensenPoly G d) = _
    rw [← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]
    rfl
  rw [h_lhs, Complex.ofReal_re] at h
  simp only [Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact h

theorem fallingJensenPoly_ne_zero {G : ℝ[X]} (hG0 : G.coeff 0 ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    fallingJensenPoly G d ≠ 0 := fun h0 => by
  have hev := congrArg (fun T : ℝ[X] => T.eval 0) h0
  rw [Polynomial.eval_zero, fallingJensenPoly_eval_real G hd 0] at hev
  have hsum : (∑ k ∈ Finset.range (G.natDegree + 1), G.coeff k * fallingWeight d k * (0 : ℝ) ^ k) =
      G.coeff 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [fallingWeight]
    · intro k _ hk; simp [zero_pow hk]
    · intro h0_not; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0_not
  rw [hsum] at hev
  exact hG0 hev

end

#print axioms linFactor_coeff_zero
#print axioms linFactor_coeff_nonneg
#print axioms linFactor_eval_complex
#print axioms linFactor_roots_complex
#print axioms quadFactor_coeff_zero
#print axioms quadFactor_coeff_nonneg
#print axioms quadFactor_eval_complex
#print axioms quadFactor_roots_complex
#print axioms coeff_nonneg_mul
#print axioms list_prod_coeff_nonneg
#print axioms list_prod_coeff_zero
#print axioms eval_ge_one_of_coeff_nonneg
#print axioms eval_mono_of_coeff_nonneg
#print axioms fallingJensenPoly_eval_complex
#print axioms fallingJensenPoly_eval_real
#print axioms fallingJensenPoly_ne_zero

end ExactFlickerTheorem.RiemannHypothesis.Research.TierAGrowingDiskFactorsPrelims
