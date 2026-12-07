module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ExplicitPoleLaplaceAndSquaredLaplaceStripPositivityBridge
set_option autoImplicit false
open scoped BigOperators
@[expose] public section

/-! # Run 32 (`32-M2b`) — Explicit-Pole Laplace, Squared/Cubic Laplace Strip Positivity & `ERH-GUARD-13`
Strictly pure exact `ℚ` bridge (`LAW-4` / `LAW-5`, `< 420`L, zero continuous imports):
1. Promotion of all `7` Saito Run 32 blueprint theorems (`x_sq_bound`, `laplace_numerator`, `squared_gap`,
   `squared_numerator`, `positive_cone`, `hybrid_criterion`, `boundary_cubic`) plus closed-boundary `K2`
   extension (`a^2 ≥ 1/2`) and exact corner polynomial `U^2 - V^2 = a^4 - 1/4`;
2. **Bonus `PROVED_EXACT` pure-`ℚ` Cubic Laplace (`K3_cub`) theorem (`cubic_laplace_unit_scale_strip_nonnegative`):**
   zero irrationality at unit scale `a = 1` (`σ = 3/2`) via `U^2 - 3*V^2 - (t^2 - 3/4)^2 = (1/4 - x^2)*(7/4 - x^2 + 14*t^2)`,
   general `a^2 ≥ 1` lift, sharpness corner `(a^2 - 1)*(a^2 + 2)`, and exact pole `(16/3)/(3/4)^3 = 1024/81`;
3. Exact `K1`/`K2`/`K3_cub` differential partial-fraction pair prices, `K3_cub(a)` general boundary pole,
   `4√2` vs `16√2` square limits, and unconditional pure-`ℚ` `ε-δ` proof of `λ_max(a)/(a - 1/2) → 2`;
4. **`ERH-GUARD-13`** (`erh_guard_13_sqrt2_binary64_artifact_and_non_complete_monotonicity`): exact
   `2*a^2 > 1 ↔ a^4 - 1/4 > 0` sign gate separating opposite-sign Pell rationals (`k = 23/24`, `k = 45/46`)
   sharing binary64 `6369051672525773 / 2^53`, sharp mixing law, and `h''(0+) = -a^2 < 0` (`(1 + a*u)*e^{-a*u}`
   is strip-positive, not completely monotone);
5. Compact master bundle `ExplicitPoleStripPositivityBundle` and `explicit_pole_strip_positivity_bundle`. -/

-- SECTION 1: PROMOTED SAITO RUN 32 BLUEPRINT (7 THEOREMS) & CLOSED-BOUNDARY EXTENSION
private theorem rat_sq_abs (x : ℚ) : |x| ^ 2 = x ^ 2 :=
  (le_total 0 x).elim (fun hx => by rw [abs_of_nonneg hx]) (fun hx => by rw [abs_of_nonpos hx]; ring)
private theorem rat_abs_lt_of_bounds {x b : ℚ} (h1 : -b < x) (h2 : x < b) : |x| < b :=
  (le_total 0 x).elim (fun hx => by rw [abs_of_nonneg hx]; exact h2) (fun hx => by rw [abs_of_nonpos hx]; linarith)
private theorem rat_sq_pos_of_ne_zero {x : ℚ} (hx : x ≠ 0) : 0 < x ^ 2 :=
  (lt_or_gt_of_ne hx).elim (fun h => by
    have hsq : x ^ 2 = (-x) * (-x) := by ring
    rw [hsq]; exact mul_pos (by linarith) (by linarith)) (fun h => pow_pos h 2)
private theorem nonneg_of_mul_nonneg_left {k x : ℚ} (hk : 0 < k) (h : 0 ≤ k * x) : 0 ≤ x := by nlinarith
private theorem pos_of_mul_pos_left {k x : ℚ} (hk : 0 < k) (h : 0 < k * x) : 0 < x := by nlinarith
private theorem lt_of_mul_sub_pos {A B C D : ℚ} (h1 : 0 < A) (h2 : 0 < B) (h3 : C - D = A * B) : D < C := by have := mul_pos h1 h2; linarith
private theorem le_of_mul_sub_nonneg {A B C D : ℚ} (h1 : 0 ≤ A) (h2 : 0 ≤ B) (h3 : C - D = A * B) : D ≤ C := by have := mul_nonneg h1 h2; linarith
private theorem prod3_ext {a b c d e f : ℚ} (h1 : a = d) (h2 : b = e) (h3 : c = f) : (a, b, c) = (d, e, f) := Prod.ext h1 (Prod.ext h2 h3)

/-- **1. `x_sq_bound`:** On the closed critical strip `|x| ≤ 1/2`, `x^2 ≤ 1/4`. -/
theorem x_sq_bound (x : ℚ) (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  have h1 : 0 ≤ (1 : ℚ) / 2 + x := by linarith [(abs_le.mp hx).1]
  nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp hx).2) h1]
/-- **2. `laplace_numerator`:** For `1/2 < a` and `|x| ≤ 1/2`, the `K1` numerator `a^2 - x^2 + t^2 > 0`. -/
theorem laplace_numerator (a x t : ℚ) (ha : 1 / 2 < a) (hx : |x| ≤ 1 / 2) : 0 < a ^ 2 - x ^ 2 + t ^ 2 := by
  have h : 0 < (a - 1 / 2) * (a + 1 / 2) := mul_pos (by linarith) (by linarith)
  nlinarith [x_sq_bound x hx, sq_nonneg t]
/-- **3. `squared_gap`:** For `1/2 < a^2` and `|x| ≤ 1/2`, `U - |V| = a^2 - x^2 + t^2 - 2|x||t| > 0`. -/
theorem squared_gap (a x t : ℚ) (ha : 1 / 2 < a ^ 2) (hx : |x| ≤ 1 / 2) :
    0 < a ^ 2 - x ^ 2 + t ^ 2 - 2 * |x| * |t| := by
  have hx2 : |x| ^ 2 = x ^ 2 := rat_sq_abs x; have ht2 : |t| ^ 2 = t ^ 2 := rat_sq_abs t
  nlinarith [x_sq_bound x hx, sq_nonneg (|t| - |x|)]
/-- **4. `squared_numerator`:** For `1/2 < a^2` and `|x| ≤ 1/2`, the `K2` real numerator `U^2 - V^2 > 0`. -/
theorem squared_numerator (a x t : ℚ) (ha : 1 / 2 < a ^ 2) (hx : |x| ≤ 1 / 2) :
    0 < (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 - (2 * |x| * |t|) ^ 2 := by
  have h := squared_gap a x t ha hx
  have v : 0 ≤ 2 * |x| * |t| := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg x)) (abs_nonneg t)
  exact lt_of_mul_sub_pos h (by linarith : 0 < a ^ 2 - x ^ 2 + t ^ 2 + 2 * |x| * |t|) (by ring)
/-- **5. `positive_cone`:** A nonnegative finite conic combination with one strictly positive term is positive. -/
theorem positive_cone {ι : Type*} (s : Finset ι) (w h : ι → ℚ) (j : ι) (hj : j ∈ s) (hjpos : 0 < w j * h j)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hh : ∀ i ∈ s, 0 ≤ h i) : 0 < ∑ i ∈ s, w i * h i :=
  lt_of_lt_of_le hjpos (Finset.single_le_sum (fun i hi => mul_nonneg (hw i hi) (hh i hi)) hj)
/-- **6. `hybrid_criterion`:** Exact rational numerator equivalence for same-scale `K1 + r*K2` strip nonnegativity. -/
theorem hybrid_criterion (a u v r : ℚ) (ha : 0 < a) (den : 0 < u ^ 2 + v ^ 2) :
    (0 ≤ a * u / (u ^ 2 + v ^ 2) + r * 2 * a ^ 3 * (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2) ↔
      0 ≤ u * (u ^ 2 + v ^ 2) + 2 * a ^ 2 * r * (u ^ 2 - v ^ 2) := by
  have h : a * u / (u ^ 2 + v ^ 2) + r * 2 * a ^ 3 * (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2 =
      a * (u * (u ^ 2 + v ^ 2) + 2 * a ^ 2 * r * (u ^ 2 - v ^ 2)) / (u ^ 2 + v ^ 2) ^ 2 := by
    field_simp [ne_of_gt den]
  rw [h, le_div_iff₀ (pow_pos den 2), zero_mul]
  exact ⟨fun h0 => nonneg_of_mul_nonneg_left ha h0, fun h0 => mul_nonneg (le_of_lt ha) h0⟩
/-- **7. `boundary_cubic`:** Exact cubic polynomial expansion of the same-scale hybrid on the strip edge `|x| = 1/2`. -/
theorem boundary_cubic (a u c lam : ℚ) :
    u * (u ^ 2 + u - c) + 2 * a ^ 2 * lam * (u ^ 2 - u + c) =
      u ^ 3 + (1 + 2 * a ^ 2 * lam) * u ^ 2 - (c + 2 * a ^ 2 * lam) * u + 2 * a ^ 2 * lam * c := by ring
/-- **8. Closed-Boundary `K2` Extension & Strip-Corner Identity (`x = t = 1/2 ↦ a^4 - 1/4`):** -/
theorem squared_numerator_boundary_nonneg_and_corner (a x t : ℚ) :
    (1 / 2 ≤ a ^ 2 → |x| ≤ 1 / 2 → 0 ≤ (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 - (2 * |x| * |t|) ^ 2) ∧
    ((a ^ 2 - (1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) ^ 2) ^ 2 - (2 * (1 / 2 : ℚ) * (1 / 2 : ℚ)) ^ 2 = a ^ 4 - 1 / 4) := by
  refine ⟨fun ha hx => ?_, by ring⟩
  have hx2 : |x| ^ 2 = x ^ 2 := rat_sq_abs x; have ht2 : |t| ^ 2 = t ^ 2 := rat_sq_abs t
  have hgap : 0 ≤ a ^ 2 - x ^ 2 + t ^ 2 - 2 * |x| * |t| := by nlinarith [x_sq_bound x hx, sq_nonneg (|t| - |x|)]
  have hv : 0 ≤ 2 * |x| * |t| := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg x)) (abs_nonneg t)
  exact le_of_mul_sub_nonneg hgap (by linarith : 0 ≤ a ^ 2 - x ^ 2 + t ^ 2 + 2 * |x| * |t|) (by ring)

-- SECTION 2: BONUS `PROVED_EXACT` PURE-`ℚ` CUBIC LAPLACE (`a = 1`, `σ = 3/2`) & EXACT POLE PRICES
def k1RealPairPrice (a x : ℚ) : ℚ := 2 * a / (a ^ 2 - x ^ 2)
def k2RealPairPrice (a x : ℚ) : ℚ := 4 * a ^ 3 / (a ^ 2 - x ^ 2) ^ 2
def k3CubicRealPairPrice (a x : ℚ) : ℚ := (16 / 3 : ℚ) * a ^ 5 / (a ^ 2 - x ^ 2) ^ 3

/-- **9. `cubic_laplace_unit_scale_strip_nonnegative` (`PROVED_EXACT`):**
    Exact rational unit scale `a = 1` (`σ = 3/2`): `U > 0`, `(t^2 - 3/4)^2 ≤ U^2 - 3*V^2`, `0 ≤ U*(U^2 - 3*V^2)`. -/
theorem cubic_laplace_unit_scale_strip_nonnegative (x t : ℚ) (hx : x ^ 2 ≤ 1 / 4) :
    let U : ℚ := 1 - x ^ 2 + t ^ 2; let V : ℚ := 2 * x * t
    0 < U ∧ (t ^ 2 - 3 / 4) ^ 2 ≤ U ^ 2 - 3 * V ^ 2 ∧ 0 ≤ U * (U ^ 2 - 3 * V ^ 2) := by
  dsimp only; have hU : 0 < 1 - x ^ 2 + t ^ 2 := by linarith [sq_nonneg t]
  have hMid : (t ^ 2 - 3 / 4) ^ 2 ≤ (1 - x ^ 2 + t ^ 2) ^ 2 - 3 * (2 * x * t) ^ 2 :=
    le_of_mul_sub_nonneg (by linarith : 0 ≤ 1 / 4 - x ^ 2) (by linarith [sq_nonneg t] : 0 ≤ 7 / 4 - x ^ 2 + 14 * t ^ 2) (by ring)
  exact ⟨hU, hMid, mul_nonneg (le_of_lt hU) (le_trans (sq_nonneg _) hMid)⟩
/-- **10. General `a^2 ≥ 1` Cubic Laplace Strip Nonnegativity (`σ ≥ 3/2`):** -/
theorem cubic_laplace_general_scale_strip_nonnegative (a x t : ℚ) (ha : 1 ≤ a ^ 2) (hx : x ^ 2 ≤ 1 / 4) :
    let U : ℚ := a ^ 2 - x ^ 2 + t ^ 2; let V : ℚ := 2 * x * t
    0 < U ∧ (t ^ 2 - 3 / 4) ^ 2 ≤ U ^ 2 - 3 * V ^ 2 ∧ 0 ≤ U * (U ^ 2 - 3 * V ^ 2) := by
  dsimp only; have hU : 0 < a ^ 2 - x ^ 2 + t ^ 2 := by linarith [sq_nonneg t]
  have hId : (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 - 3 * (2 * x * t) ^ 2 - (t ^ 2 - 3 / 4) ^ 2 =
      2 * ((a ^ 2 - 1) + (1 / 4 - x ^ 2)) * (t ^ 2 + 3 / 4) + ((a ^ 2 - 1) + (1 / 4 - x ^ 2)) ^ 2 + 12 * (1 / 4 - x ^ 2) * t ^ 2 := by ring
  have h1 : 0 ≤ 2 * ((a ^ 2 - 1) + (1 / 4 - x ^ 2)) * (t ^ 2 + 3 / 4) := mul_nonneg (by linarith) (by linarith [sq_nonneg t])
  have h2 : 0 ≤ ((a ^ 2 - 1) + (1 / 4 - x ^ 2)) ^ 2 := sq_nonneg _; have h3 : 0 ≤ 12 * (1 / 4 - x ^ 2) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
  have hMid : (t ^ 2 - 3 / 4) ^ 2 ≤ (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 - 3 * (2 * x * t) ^ 2 := by linarith
  exact ⟨hU, hMid, mul_nonneg (le_of_lt hU) (le_trans (sq_nonneg _) hMid)⟩
/-- **11. Cubic Laplace Sharpness Corner (`x = 1/2, t^2 = 3/4`):** exact threshold `a^2 = 1` (`σ = 3/2`). -/
theorem cubic_laplace_sharpness_corner (a : ℚ) :
    (a ^ 2 - (1 / 2 : ℚ) ^ 2 + 3 / 4) ^ 2 - 3 * (4 * (1 / 2 : ℚ) ^ 2 * (3 / 4)) = (a ^ 2 - 1) * (a ^ 2 + 2) := by ring
/-- **12. Exact `K1`/`K2`/`K3_cub` Pole & Pair Prices (`1024/81` Unit-Scale Pole, Differential Lift & `4√2` vs `16√2`):** -/
theorem cubic_laplace_pole_and_operator_prices :
    (k3CubicRealPairPrice 1 (1 / 2) = (16 / 3 : ℚ) / (3 / 4) ^ 3 ∧ (16 / 3 : ℚ) / (3 / 4) ^ 3 = 1024 / 81) ∧
    (∀ a : ℚ, k3CubicRealPairPrice a (1 / 2) = (16 / 3 : ℚ) * a ^ 5 / (a ^ 2 - 1 / 4) ^ 3) ∧
    (∀ a : ℚ, a ≠ 0 → k1RealPairPrice a 0 = 2 / a ∧ k2RealPairPrice a 0 = 4 / a ∧ k3CubicRealPairPrice a 0 = 16 / (3 * a)) ∧
    (∀ a x : ℚ, a - x ≠ 0 → a + x ≠ 0 →
      1 / (a - x) + 1 / (a + x) = k1RealPairPrice a x ∧
      k1RealPairPrice a x + a * (1 / (a - x) ^ 2 + 1 / (a + x) ^ 2) = k2RealPairPrice a x ∧
      k2RealPairPrice a x + (2 * a ^ 2 / 3) * (1 / (a - x) ^ 3 + 1 / (a + x) ^ 3) = k3CubicRealPairPrice a x) ∧
    (k1RealPairPrice 1 (1 / 2) = 8 / 3 ∧ k2RealPairPrice 1 (1 / 2) = 64 / 9 ∧
      k3CubicRealPairPrice 1 0 = 16 / 3 ∧ k2RealPairPrice (3 / 4) 0 = 16 / 3 ∧ k2RealPairPrice (3 / 4) (1 / 2) = 432 / 25) ∧
    ((∀ a : ℚ, a ≠ 0 → (k2RealPairPrice a 0) ^ 2 = 16 / a ^ 2 ∧
        (k2RealPairPrice a (1 / 2)) ^ 2 = 16 * a ^ 6 / (a ^ 2 - 1 / 4) ^ 4) ∧
      (4 / (1 / 2 : ℚ) = 8 ∧ 16 / (1 / 2 : ℚ) = 32 ∧ 16 * (1 / 2 : ℚ) ^ 3 / ((1 / 2 : ℚ) - 1 / 4) ^ 4 = 512)) := by
  refine ⟨⟨by unfold k3CubicRealPairPrice; norm_num, by norm_num⟩,
    fun a => by unfold k3CubicRealPairPrice; rw [show (1 / 2 : ℚ) ^ 2 = 1 / 4 by norm_num],
    fun a ha => ?_, fun a x h1 h2 => ?_,
    ⟨by unfold k1RealPairPrice; norm_num, by unfold k2RealPairPrice; norm_num, by unfold k3CubicRealPairPrice; norm_num,
      by unfold k2RealPairPrice; norm_num, by unfold k2RealPairPrice; norm_num⟩,
    ⟨fun a ha => ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩⟩
  · have h0 : a ^ 2 - (0 : ℚ) ^ 2 = a ^ 2 := by ring
    exact ⟨by unfold k1RealPairPrice; rw [h0]; field_simp [ha],
      by unfold k2RealPairPrice; rw [h0]; field_simp [ha],
      by unfold k3CubicRealPairPrice; rw [h0]; field_simp [ha]⟩
  · have h3 : a ^ 2 - x ^ 2 ≠ 0 := by rw [show a ^ 2 - x ^ 2 = (a - x) * (a + x) by ring]; exact mul_ne_zero h1 h2
    exact ⟨by unfold k1RealPairPrice; field_simp [h1, h2, h3]; ring,
      by unfold k1RealPairPrice k2RealPairPrice; field_simp [h1, h2, h3]; ring,
      by unfold k2RealPairPrice k3CubicRealPairPrice; field_simp [h1, h2, h3]; ring⟩
  · exact ⟨by unfold k2RealPairPrice; rw [show a ^ 2 - (0 : ℚ) ^ 2 = a ^ 2 by ring]; field_simp [ha]; ring,
      by unfold k2RealPairPrice; rw [show (1 / 2 : ℚ) ^ 2 = 1 / 4 by norm_num, div_pow]; congr 1 <;> ring⟩

-- SECTION 3: SHARP HYBRID MIXING LAW `λ_max(a) ~ 2*(a - 1/2)` & NON-COMPLETE-MONOTONICITY
def hybridStripNumerator (a x t lam : ℚ) : ℚ :=
  let U : ℚ := a ^ 2 - x ^ 2 + t ^ 2; let V : ℚ := 2 * x * t
  U * (U ^ 2 + V ^ 2) + 2 * a ^ 2 * lam * (U ^ 2 - V ^ 2)
def expPrefactorDeriv (a c₀ c₁ c₂ : ℚ) : ℚ × ℚ × ℚ := (c₁ - a * c₀, 2 * c₂ - a * c₁, -a * c₂)
def expPrefactorDeriv2 (a c₀ c₁ c₂ : ℚ) : ℚ × ℚ × ℚ :=
  let d := expPrefactorDeriv a c₀ c₁ c₂; expPrefactorDeriv a d.1 d.2.1 d.2.2

/-- **13. Universal Strip-Positive Hybrid Lower Bound (`0 ≤ lam ≤ (a^2 - 1/4)/(2*a^2)`):** -/
theorem hybrid_lower_bound_global_strip_positive (a x t lam : ℚ)
    (ha : 1 / 2 < a) (hx : |x| ≤ 1 / 2) (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ (a ^ 2 - 1 / 4) / (2 * a ^ 2)) :
    0 < hybridStripNumerator a x t lam := by
  have h2a2 : 0 < 2 * a ^ 2 := mul_pos (by norm_num) (pow_pos (by linarith) 2)
  have hb_le : 2 * a ^ 2 * lam ≤ a ^ 2 - 1 / 4 := by
    have hmul := (le_div_iff₀ h2a2).mp hlam_le
    linarith [show lam * (2 * a ^ 2) = 2 * a ^ 2 * lam by ring]
  have hb0 : 0 ≤ 2 * a ^ 2 * lam := mul_nonneg (le_of_lt h2a2) hlam0
  have hU_pos : 0 < a ^ 2 - x ^ 2 + t ^ 2 := laplace_numerator a x t ha hx
  have hU_ge_b : 0 ≤ (a ^ 2 - x ^ 2 + t ^ 2) - 2 * a ^ 2 * lam := by linarith [x_sq_bound x hx, sq_nonneg t]
  have hid : hybridStripNumerator a x t lam = (a ^ 2 - x ^ 2 + t ^ 2) ^ 3 + (2 * a ^ 2 * lam) * (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 +
      ((a ^ 2 - x ^ 2 + t ^ 2) - 2 * a ^ 2 * lam) * (2 * x * t) ^ 2 := by unfold hybridStripNumerator; ring
  have ht1 : 0 < (a ^ 2 - x ^ 2 + t ^ 2) ^ 3 := pow_pos hU_pos 3; have ht2 : 0 ≤ (2 * a ^ 2 * lam) * (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 := mul_nonneg hb0 (sq_nonneg _)
  have ht3 : 0 ≤ ((a ^ 2 - x ^ 2 + t ^ 2) - 2 * a ^ 2 * lam) * (2 * x * t) ^ 2 := mul_nonneg hU_ge_b (sq_nonneg _); linarith
/-- **14. Boundary Cubic Realization & SOS Positivity at `b = c`:** -/
theorem hybrid_boundary_cubic_realization (a t lam : ℚ) :
    let c : ℚ := a ^ 2 - 1 / 4; let u : ℚ := c + t ^ 2
    hybridStripNumerator a (1 / 2) t lam =
      u ^ 3 + (1 + 2 * a ^ 2 * lam) * u ^ 2 - (c + 2 * a ^ 2 * lam) * u + 2 * a ^ 2 * lam * c ∧
    u * (u ^ 2 + u - c) + c * (u ^ 2 - u + c) = u ^ 3 + c * u ^ 2 + (u - c) ^ 2 := by
  dsimp only; refine ⟨?_, by ring⟩
  rw [← boundary_cubic a (a ^ 2 - 1 / 4 + t ^ 2) (a ^ 2 - 1 / 4) lam]; unfold hybridStripNumerator; ring
/-- **15. Unconditional Pure-`ℚ` Sharp Hybrid Mixing Law (`λ_max(a) / (a - 1/2) → 2` as `a ↓ 1/2`):** -/
theorem sharp_hybrid_mixing_law_asymptotic_two (ε : ℚ) (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ a : ℚ, 1 / 2 < a → a < 1 / 2 + δ →
      let lamLo : ℚ := (a ^ 2 - 1 / 4) / (2 * a ^ 2)
      (0 < lamLo ∧ 2 - ε < lamLo / (a - 1 / 2) ∧ lamLo / (a - 1 / 2) < 2 ∧
        ∀ x t : ℚ, |x| ≤ 1 / 2 → 0 < hybridStripNumerator a x t lamLo) ∧
      (∀ lam : ℚ, (∀ x t : ℚ, |x| ≤ 1 / 2 → 0 ≤ hybridStripNumerator a x t lam) → lam / (a - 1 / 2) < 2 + ε) := by
  let e : ℚ := min ε 1; have he_pos : 0 < e := lt_min hε (by norm_num)
  have he_le_eps : e ≤ ε := min_le_left ε 1; have he_le_one : e ≤ 1 := min_le_right ε 1
  let q : ℚ := 4 / e + 6; have h4e : 4 ≤ 4 / e := (le_div_iff₀ he_pos).mpr (by linarith)
  have hq_ge : 10 ≤ q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have h2q3 : 0 < 2 * q ^ 3 := mul_pos (by norm_num) (pow_pos hq_pos 3)
  have heq_mul : e * q = 4 + 6 * e := by dsimp only [q]; field_simp [ne_of_gt he_pos]
  refine ⟨min (e / 8) (1 / (2 * q ^ 3)), lt_min (by linarith) (div_pos (by norm_num) h2q3), fun a ha_lo ha_hi => ?_⟩
  dsimp only
  have ha_sub_lt : a - 1 / 2 < min (e / 8) (1 / (2 * q ^ 3)) := by linarith
  have ha_d1 : a - 1 / 2 < e / 8 := lt_of_lt_of_le ha_sub_lt (min_le_left _ _)
  have ha_d2 : a - 1 / 2 < 1 / (2 * q ^ 3) := lt_of_lt_of_le ha_sub_lt (min_le_right _ _)
  have ha_pos : 0 < a := by linarith
  have ha_sub_pos : 0 < a - 1 / 2 := by linarith
  have h2a2_pos : 0 < 2 * a ^ 2 := mul_pos (by norm_num) (pow_pos ha_pos 2)
  have hc_pos : 0 < a ^ 2 - 1 / 4 := lt_of_mul_sub_pos ha_sub_pos (by linarith : (0 : ℚ) < a + 1 / 2) (by ring)
  have hlamLo_pos : 0 < (a ^ 2 - 1 / 4) / (2 * a ^ 2) := div_pos hc_pos h2a2_pos
  have hratio_eq : ((a ^ 2 - 1 / 4) / (2 * a ^ 2)) / (a - 1 / 2) = (a + 1 / 2) / (2 * a ^ 2) := by
    rw [div_right_comm, show a ^ 2 - 1 / 4 = (a + 1 / 2) * (a - 1 / 2) by ring, mul_div_cancel_right₀ _ (ne_of_gt ha_sub_pos)]
  refine ⟨⟨hlamLo_pos, ?_, ?_,
    fun x t hx => hybrid_lower_bound_global_strip_positive a x t _ ha_lo hx (le_of_lt hlamLo_pos) le_rfl⟩,
    fun lam hlam => ?_⟩
  · rw [hratio_eq, lt_div_iff₀ h2a2_pos]
    have h1 : (a - 1 / 2) * (4 * a + 1) < 4 * (a - 1 / 2) := lt_of_mul_sub_pos ha_sub_pos (by linarith : (0 : ℚ) < 4 - (4 * a + 1)) (by ring)
    have h2 : e / 2 < e * (2 * a ^ 2) := lt_of_mul_sub_pos he_pos (by linarith : (0 : ℚ) < 2 * a ^ 2 - 1 / 2) (by ring)
    have h3 : (2 - ε) * (2 * a ^ 2) ≤ (2 - e) * (2 * a ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h2a2_pos)
    have hlin : (2 - e) * (2 * a ^ 2) - (a + 1 / 2) = (a - 1 / 2) * (4 * a + 1) - e * (2 * a ^ 2) := by ring
    linarith
  · rw [hratio_eq, div_lt_iff₀ h2a2_pos]; exact lt_of_mul_sub_pos ha_sub_pos (by linarith : (0 : ℚ) < 4 * a + 1) (by ring)
  · let c : ℚ := a ^ 2 - 1 / 4; let y : ℚ := q ^ 2 * c
    have hx_half : |(1 / 2 : ℚ)| ≤ 1 / 2 := by rw [abs_of_nonneg (by norm_num)]
    have hpt : 0 ≤ hybridStripNumerator a (1 / 2) (q * c) lam := hlam (1 / 2) (q * c) hx_half
    have hpt_eq : hybridStripNumerator a (1 / 2) (q * c) lam =
        c ^ 3 * (1 + y) * ((1 + y) ^ 2 + q ^ 2) - 2 * a ^ 2 * lam * c ^ 2 * (q ^ 2 - (1 + y) ^ 2) := by unfold hybridStripNumerator; dsimp only [c, y]; ring
    have h2q3_mul : (a - 1 / 2) * (2 * q ^ 3) < 1 := (lt_div_iff₀ h2q3).mp ha_d2
    have hc_lt : c < 2 * (a - 1 / 2) := lt_of_mul_sub_pos ha_sub_pos (by linarith : (0 : ℚ) < 3 / 2 - a) (by dsimp only [c]; ring)
    have hcq3 : c * q ^ 3 < (a - 1 / 2) * (2 * q ^ 3) := lt_of_mul_sub_pos (by linarith : 0 < 2 * (a - 1 / 2) - c) (pow_pos hq_pos 3) (by ring)
    have hy_pos : 0 < y := mul_pos (pow_pos hq_pos 2) hc_pos
    have hyq : y * q < 1 := by linarith [show y * q = c * q ^ 3 by dsimp only [y]; ring]
    have hy_small : 10 * y ≤ y * q := le_of_mul_sub_nonneg (by linarith : (0 : ℚ) ≤ q - 10) (le_of_lt hy_pos) (by ring)
    have h1y2 : (1 + y) ^ 2 < 121 / 100 := lt_of_mul_sub_pos (by linarith : (0 : ℚ) < 11 / 10 - (1 + y)) (by linarith : (0 : ℚ) < 11 / 10 + (1 + y)) (by ring)
    have hq2_ge : 100 ≤ q ^ 2 := le_of_mul_sub_nonneg (by linarith : (0 : ℚ) ≤ q - 10) (by linarith : (0 : ℚ) ≤ q + 10) (by ring)
    have hden_pos : 0 < q ^ 2 - (1 + y) ^ 2 := by linarith
    have hL1 : (1 + y) * ((1 + y) ^ 2 + q ^ 2) < (1 + y) * (2 + q ^ 2) := lt_of_mul_sub_pos (by linarith : (0 : ℚ) < 1 + y) (by linarith : (0 : ℚ) < 2 - (1 + y) ^ 2) (by ring)
    have hyq2 : y * q ^ 2 < q := lt_of_mul_sub_pos (by linarith : (0 : ℚ) < 1 - y * q) hq_pos (by ring)
    have hL2 : (1 + y) * (2 + q ^ 2) = q ^ 2 + y * q ^ 2 + 2 + 2 * y := by ring
    have hR1 : (1 + e / 2) * (q ^ 2 - 2) < (1 + e / 2) * (q ^ 2 - (1 + y) ^ 2) := lt_of_mul_sub_pos (by linarith : (0 : ℚ) < 1 + e / 2) (by linarith : (0 : ℚ) < 2 - (1 + y) ^ 2) (by ring)
    have heq2 : (e / 2) * q ^ 2 = 2 * q + 3 * e * q := by
      rw [show (e / 2) * q ^ 2 = (e * q) * q / 2 by ring, heq_mul]; ring
    have h3eq : 0 < 3 * e * q := mul_pos (by linarith) hq_pos; have hR2 : (1 + e / 2) * (q ^ 2 - 2) = q ^ 2 + (e / 2) * q ^ 2 - 2 - e := by ring
    have hmain : (1 + y) * ((1 + y) ^ 2 + q ^ 2) < (1 + e / 2) * (q ^ 2 - (1 + y) ^ 2) := by linarith
    have hstep1 : 0 ≤ c * (1 + y) * ((1 + y) ^ 2 + q ^ 2) - 2 * a ^ 2 * lam * (q ^ 2 - (1 + y) ^ 2) := by
      apply nonneg_of_mul_nonneg_left (pow_pos hc_pos 2)
      have heq : (a ^ 2 - 1 / 4) ^ 2 * (c * (1 + y) * ((1 + y) ^ 2 + q ^ 2) - 2 * a ^ 2 * lam * (q ^ 2 - (1 + y) ^ 2)) = hybridStripNumerator a (1 / 2) (q * c) lam := by rw [hpt_eq]; dsimp only [c]; ring
      rw [heq]; exact hpt
    have hstep2 : 0 < c * (1 + e / 2) - 2 * a ^ 2 * lam := by
      apply pos_of_mul_pos_left hden_pos
      have : 0 < c * ((1 + e / 2) * (q ^ 2 - (1 + y) ^ 2) - (1 + y) * ((1 + y) ^ 2 + q ^ 2)) := mul_pos hc_pos (by linarith)
      have : (q ^ 2 - (1 + y) ^ 2) * (c * (1 + e / 2) - 2 * a ^ 2 * lam) =
          c * ((1 + e / 2) * (q ^ 2 - (1 + y) ^ 2) - (1 + y) * ((1 + y) ^ 2 + q ^ 2)) +
          (c * (1 + y) * ((1 + y) ^ 2 + q ^ 2) - 2 * a ^ 2 * lam * (q ^ 2 - (1 + y) ^ 2)) := by ring
      linarith
    have hstep3 : c * (1 + e / 2) < 2 * a ^ 2 * ((a - 1 / 2) * (2 + e)) :=
      lt_of_mul_sub_pos (mul_pos (pow_pos ha_sub_pos 2) (by linarith : (0 : ℚ) < 4 * a + 1)) (by linarith : (0 : ℚ) < 1 + e / 2) (by dsimp only [c]; ring)
    have hlam_lt : lam < (a - 1 / 2) * (2 + e) := by
      have hdiff : 0 < 2 * a ^ 2 * ((a - 1 / 2) * (2 + e) - lam) := by
        linarith [show 2 * a ^ 2 * ((a - 1 / 2) * (2 + e) - lam) = 2 * a ^ 2 * ((a - 1 / 2) * (2 + e)) - 2 * a ^ 2 * lam by ring]
      linarith [pos_of_mul_pos_left h2a2_pos hdiff]
    have hlam_eps_le : (a - 1 / 2) * (2 + e) ≤ (2 + ε) * (a - 1 / 2) := le_of_mul_sub_nonneg (le_of_lt ha_sub_pos) (by linarith : (0 : ℚ) ≤ ε - e) (by ring)
    exact (div_lt_iff₀ ha_sub_pos).mpr (by linarith)
/-- **16. Exact Non-Complete-Monotonicity Check (`h₂''(0+) = -a^2 < 0`, `h₃''(0+) = -a^2/3 < 0`):**
    `(1 + a*u)*e^{-a*u}` is strip-positive (`a^2 > 1/2`), NOT completely monotone (`h₂'(0+) = 0`, `h₂''(0+) = -a^2 < 0`). -/
theorem squared_and_cubic_profiles_not_completely_monotone (a : ℚ) (ha : a ≠ 0) :
    (expPrefactorDeriv a 1 0 0 = (-a, 0, 0) ∧ expPrefactorDeriv2 a 1 0 0 = (a ^ 2, 0, 0) ∧
      0 < (expPrefactorDeriv2 a 1 0 0).1) ∧
    (expPrefactorDeriv a 1 a 0 = (0, -a ^ 2, 0) ∧ expPrefactorDeriv2 a 1 a 0 = (-a ^ 2, a ^ 3, 0) ∧
      (expPrefactorDeriv a 1 a 0).1 = 0 ∧ (expPrefactorDeriv2 a 1 a 0).1 = -a ^ 2 ∧
      (expPrefactorDeriv2 a 1 a 0).1 < 0 ∧
      (0 < a → ∀ u : ℚ, u < 1 / a → (expPrefactorDeriv2 a 1 a 0).1 + (expPrefactorDeriv2 a 1 a 0).2.1 * u < 0)) ∧
    (expPrefactorDeriv a 1 a (a ^ 2 / 3) = (0, -a ^ 2 / 3, -a ^ 3 / 3) ∧
      expPrefactorDeriv2 a 1 a (a ^ 2 / 3) = (-a ^ 2 / 3, -a ^ 3 / 3, a ^ 4 / 3) ∧
      (expPrefactorDeriv2 a 1 a (a ^ 2 / 3)).1 < 0) := by
  have ha2 : 0 < a ^ 2 := rat_sq_pos_of_ne_zero ha
  have hk1d1 : expPrefactorDeriv a 1 0 0 = (-a, 0, 0) := by unfold expPrefactorDeriv; exact prod3_ext (by ring) (by ring) (by ring)
  have hk1d2 : expPrefactorDeriv2 a 1 0 0 = (a ^ 2, 0, 0) := by unfold expPrefactorDeriv2 expPrefactorDeriv; dsimp only; exact prod3_ext (by ring) (by ring) (by ring)
  have hk2d1 : expPrefactorDeriv a 1 a 0 = (0, -a ^ 2, 0) := by unfold expPrefactorDeriv; exact prod3_ext (by ring) (by ring) (by ring)
  have hk2d2 : expPrefactorDeriv2 a 1 a 0 = (-a ^ 2, a ^ 3, 0) := by unfold expPrefactorDeriv2 expPrefactorDeriv; dsimp only; exact prod3_ext (by ring) (by ring) (by ring)
  have hk3d1 : expPrefactorDeriv a 1 a (a ^ 2 / 3) = (0, -a ^ 2 / 3, -a ^ 3 / 3) := by unfold expPrefactorDeriv; exact prod3_ext (by ring) (by ring) (by ring)
  have hk3d2 : expPrefactorDeriv2 a 1 a (a ^ 2 / 3) = (-a ^ 2 / 3, -a ^ 3 / 3, a ^ 4 / 3) := by unfold expPrefactorDeriv2 expPrefactorDeriv; dsimp only; exact prod3_ext (by ring) (by ring) (by ring)
  refine ⟨⟨hk1d1, hk1d2, by rw [hk1d2]; exact ha2⟩,
    ⟨hk2d1, hk2d2, by rw [hk2d1], by rw [hk2d2], by rw [hk2d2]; dsimp only; linarith, fun hapos u hu => ?_⟩,
    ⟨hk3d1, hk3d2, by rw [hk3d2]; dsimp only; linarith⟩⟩
  rw [hk2d2]; dsimp only; have hua : u * a < 1 := (lt_div_iff₀ hapos).mp hu
  exact lt_of_mul_sub_pos ha2 (by linarith : (0 : ℚ) < 1 - u * a) (by ring)

end

-- SECTION 4 (`public section`, non-exposed for `.olean` budget): `ERH-GUARD-13`
public section

/-- IEEE-754 binary64 rounding target `6369051672525773 / 2^53` for `1/√2` and exact Pell pairs (`irrational_audit.json`). -/
def binary64InvSqrt2 : ℚ := 6369051672525773 / 9007199254740992
def pellA23 : ℚ := 225058681 / 318281039
def pellA24 : ℚ := 543339720 / 768398401
def pellA45 : ℚ := 59341817924539925 / 83922003724759193
def pellA46 : ℚ := 143263821649299118 / 202605639573839043
def missionK2CutoffA : ℚ := 7072 / 10000

/-- **17. Exact Rational Corner Sign Gate (`a^4 - 1/4` vs `2*a^2 - 1`):** -/
theorem corner_k2_sign_gate (a : ℚ) :
    (0 < a ^ 4 - 1 / 4 ↔ 1 < 2 * a ^ 2) ∧ (a ^ 4 - 1 / 4 = 0 ↔ 2 * a ^ 2 = 1) ∧ (a ^ 4 - 1 / 4 < 0 ↔ 2 * a ^ 2 < 1) := by
  have hpos : 0 < (2 * a ^ 2 + 1) / 4 := by linarith [sq_nonneg a]
  have hfac : a ^ 4 - 1 / 4 = (2 * a ^ 2 - 1) * ((2 * a ^ 2 + 1) / 4) := by ring
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hfac, mul_comm] at h; have := pos_of_mul_pos_left hpos h; linarith
  · rw [hfac]; exact mul_pos (by linarith) hpos
  · rw [hfac] at h; rcases mul_eq_zero.mp h with h1 | h2 <;> linarith
  · rw [hfac, show 2 * a ^ 2 - 1 = 0 by linarith, zero_mul]
  · rw [hfac] at h
    have hpos' : 0 < ((2 * a ^ 2 + 1) / 4) * (1 - 2 * a ^ 2) := by
      linarith [show ((2 * a ^ 2 + 1) / 4) * (1 - 2 * a ^ 2) = -((2 * a ^ 2 - 1) * ((2 * a ^ 2 + 1) / 4)) by ring]
    linarith [pos_of_mul_pos_left hpos hpos']
  · exact lt_of_mul_sub_pos (by linarith : 0 < 1 - 2 * a ^ 2) hpos (by ring)
/-- **18. Pell-to-Corner Rational Sign Bridge:** lifts `q^2 - 2*p^2 = ±1` directly to opposite exact signs of `(p/q)^4 - 1/4`. -/
theorem pell_rational_corner_sign_bridge (p q : ℚ) (hq : q ≠ 0) :
    (q ^ 2 - 2 * p ^ 2 = -1 → 1 < 2 * (p / q) ^ 2 ∧ 0 < (p / q) ^ 4 - 1 / 4) ∧
    (q ^ 2 - 2 * p ^ 2 = 1 → 2 * (p / q) ^ 2 < 1 ∧ (p / q) ^ 4 - 1 / 4 < 0) := by
  have hq2 : 0 < q ^ 2 := rat_sq_pos_of_ne_zero hq
  have h2a : 2 * (p / q) ^ 2 - 1 = (2 * p ^ 2 - q ^ 2) / q ^ 2 := by field_simp [hq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hpos : 0 < (2 * p ^ 2 - q ^ 2) / q ^ 2 := div_pos (by linarith) hq2
    have h1 : 1 < 2 * (p / q) ^ 2 := by linarith
    exact ⟨h1, ((corner_k2_sign_gate (p / q)).1).mpr h1⟩
  · have hneg : (2 * p ^ 2 - q ^ 2) / q ^ 2 < 0 := (div_lt_iff₀ hq2).mpr (by rw [zero_mul]; linarith)
    have h1 : 2 * (p / q) ^ 2 < 1 := by linarith
    exact ⟨h1, ((corner_k2_sign_gate (p / q)).2.2).mpr h1⟩
private theorem abs_sub_binary64_lt_half_ulp (p q : ℚ) (hq : 0 < q)
    (hlo : -q < p * 18014398509481984 - 12738103345051546 * q)
    (hhi : p * 18014398509481984 - 12738103345051546 * q < q) :
    |p / q - binary64InvSqrt2| < 1 / 18014398509481984 := by
  have hden : (0 : ℚ) < q * 18014398509481984 := mul_pos hq (by norm_num)
  have hrew : p / q - binary64InvSqrt2 =
      (p * 18014398509481984 - 12738103345051546 * q) / (q * 18014398509481984) := by
    unfold binary64InvSqrt2; field_simp [ne_of_gt hq]; ring
  rw [hrew]; apply rat_abs_lt_of_bounds
  · rw [lt_div_iff₀ hden]
    linarith [show -(1 / 18014398509481984 : ℚ) * (q * 18014398509481984) = -q by ring]
  · rw [div_lt_iff₀ hden]
    linarith [show (1 / 18014398509481984 : ℚ) * (q * 18014398509481984) = q by ring]

/-- **19. `ERH-GUARD-13` Predicate (`def`, non-exposed for `.olean` budget):**
    Exact `2*a^2 > 1 ↔ a^4 - 1/4 > 0` sign gate, opposite-sign Pell pairs (`k = 23/24`, `k = 45/46`) sharing
    binary64 `6369051672525773/2^53`, sharp mixing law `λ_max(a)/(a - 1/2) → 2`, and `h₂''(0+) = -a^2 < 0`. -/
def ERHGuard13Sqrt2Binary64AndNonCompleteMonotonicity : Prop :=
  (∀ a : ℚ, (0 < a ^ 4 - 1 / 4 ↔ 1 < 2 * a ^ 2) ∧ (a ^ 4 - 1 / 4 < 0 ↔ 2 * a ^ 2 < 1)) ∧
  ((1 < 2 * pellA23 ^ 2 ∧ 0 < pellA23 ^ 4 - 1 / 4 ∧ |pellA23 - binary64InvSqrt2| < 1 / 18014398509481984) ∧
    (2 * pellA24 ^ 2 < 1 ∧ pellA24 ^ 4 - 1 / 4 < 0 ∧ |pellA24 - binary64InvSqrt2| < 1 / 18014398509481984) ∧
    (1 < 2 * pellA45 ^ 2 ∧ 0 < pellA45 ^ 4 - 1 / 4 ∧ |pellA45 - binary64InvSqrt2| < 1 / 18014398509481984) ∧
    (2 * pellA46 ^ 2 < 1 ∧ pellA46 ^ 4 - 1 / 4 < 0 ∧ |pellA46 - binary64InvSqrt2| < 1 / 18014398509481984) ∧
    (1 < 2 * missionK2CutoffA ^ 2 ∧ 0 < missionK2CutoffA ^ 4 - 1 / 4)) ∧
  (∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∀ a : ℚ, 1 / 2 < a → a < 1 / 2 + δ →
    let lamLo : ℚ := (a ^ 2 - 1 / 4) / (2 * a ^ 2)
    (2 - ε < lamLo / (a - 1 / 2) ∧ lamLo / (a - 1 / 2) < 2 ∧
      ∀ x t : ℚ, |x| ≤ 1 / 2 → 0 < hybridStripNumerator a x t lamLo) ∧
    (∀ lam : ℚ, (∀ x t : ℚ, |x| ≤ 1 / 2 → 0 ≤ hybridStripNumerator a x t lam) → lam / (a - 1 / 2) < 2 + ε)) ∧
  (∀ a : ℚ, a ≠ 0 → 0 < (expPrefactorDeriv2 a 1 0 0).1 ∧
    (expPrefactorDeriv a 1 a 0).1 = 0 ∧ (expPrefactorDeriv2 a 1 a 0).1 = -a ^ 2 ∧ (expPrefactorDeriv2 a 1 a 0).1 < 0)

theorem erh_guard_13_sqrt2_binary64_artifact_and_non_complete_monotonicity :
    ERHGuard13Sqrt2Binary64AndNonCompleteMonotonicity := by
  have h23 := (pell_rational_corner_sign_bridge 225058681 318281039 (by norm_num)).1 (by norm_num)
  have h24 := (pell_rational_corner_sign_bridge 543339720 768398401 (by norm_num)).2 (by norm_num)
  have h45 := (pell_rational_corner_sign_bridge 59341817924539925 83922003724759193 (by norm_num)).1 (by norm_num)
  have h46 := (pell_rational_corner_sign_bridge 143263821649299118 202605639573839043 (by norm_num)).2 (by norm_num)
  have hcut : 1 < 2 * missionK2CutoffA ^ 2 := by unfold missionK2CutoffA; norm_num
  refine ⟨fun a => ⟨(corner_k2_sign_gate a).1, (corner_k2_sign_gate a).2.2⟩,
    ⟨⟨h23.1, h23.2, abs_sub_binary64_lt_half_ulp 225058681 318281039 (by norm_num) (by norm_num) (by norm_num)⟩,
      ⟨h24.1, h24.2, abs_sub_binary64_lt_half_ulp 543339720 768398401 (by norm_num) (by norm_num) (by norm_num)⟩,
      ⟨h45.1, h45.2, abs_sub_binary64_lt_half_ulp 59341817924539925 83922003724759193 (by norm_num) (by norm_num) (by norm_num)⟩,
      ⟨h46.1, h46.2, abs_sub_binary64_lt_half_ulp 143263821649299118 202605639573839043 (by norm_num) (by norm_num) (by norm_num)⟩,
      ⟨hcut, ((corner_k2_sign_gate missionK2CutoffA).1).mpr hcut⟩⟩,
    fun ε hε => ?_, fun a ha => ?_⟩
  · rcases sharp_hybrid_mixing_law_asymptotic_two ε hε with ⟨δ, hδ, hbody⟩
    refine ⟨δ, hδ, fun a ha1 ha2 => ?_⟩
    rcases hbody a ha1 ha2 with ⟨⟨_, hlo, hhi, hpos⟩, hub⟩; exact ⟨⟨hlo, hhi, hpos⟩, hub⟩
  · rcases squared_and_cubic_profiles_not_completely_monotone a ha with
      ⟨⟨_, _, hk1⟩, ⟨_, _, hk2d1, hk2eq, hk2neg, _⟩, _⟩
    exact ⟨hk1, hk2d1, hk2eq, hk2neg⟩

end

-- SECTION 5 (`@[expose] public section`): COMPACT MASTER CONFORMANCE BUNDLE (`def`, NOT `abbrev`)
@[expose] public section

/-- Compact `32-M2b` master conformance bundle (`def`, not `abbrev`, keeping `.olean` strictly `< 200 KiB`). -/
def ExplicitPoleStripPositivityBundle : Prop :=
  (∀ x : ℚ, |x| ≤ 1 / 2 → x ^ 2 ≤ 1 / 4) ∧
  (∀ a x t : ℚ, 1 / 2 < a → |x| ≤ 1 / 2 → 0 < a ^ 2 - x ^ 2 + t ^ 2) ∧
  (∀ a x t : ℚ, 1 / 2 < a ^ 2 → |x| ≤ 1 / 2 →
    0 < a ^ 2 - x ^ 2 + t ^ 2 - 2 * |x| * |t| ∧ 0 < (a ^ 2 - x ^ 2 + t ^ 2) ^ 2 - (2 * |x| * |t|) ^ 2) ∧
  (∀ {ι : Type} (s : Finset ι) (w h : ι → ℚ) (j : ι), j ∈ s → 0 < w j * h j →
    (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, 0 ≤ h i) → 0 < ∑ i ∈ s, w i * h i) ∧
  (∀ a u v r : ℚ, 0 < a → 0 < u ^ 2 + v ^ 2 →
    ((0 ≤ a * u / (u ^ 2 + v ^ 2) + r * 2 * a ^ 3 * (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2) ↔
      0 ≤ u * (u ^ 2 + v ^ 2) + 2 * a ^ 2 * r * (u ^ 2 - v ^ 2))) ∧
  (∀ a u c lam : ℚ, u * (u ^ 2 + u - c) + 2 * a ^ 2 * lam * (u ^ 2 - u + c) =
    u ^ 3 + (1 + 2 * a ^ 2 * lam) * u ^ 2 - (c + 2 * a ^ 2 * lam) * u + 2 * a ^ 2 * lam * c) ∧
  (∀ x t : ℚ, x ^ 2 ≤ 1 / 4 →
    let U : ℚ := 1 - x ^ 2 + t ^ 2; let V : ℚ := 2 * x * t
    0 < U ∧ (t ^ 2 - 3 / 4) ^ 2 ≤ U ^ 2 - 3 * V ^ 2 ∧ 0 ≤ U * (U ^ 2 - 3 * V ^ 2)) ∧
  (k3CubicRealPairPrice 1 (1 / 2) = (16 / 3 : ℚ) / (3 / 4) ^ 3 ∧ (16 / 3 : ℚ) / (3 / 4) ^ 3 = 1024 / 81) ∧
  ERHGuard13Sqrt2Binary64AndNonCompleteMonotonicity

/-- **20. Master Summary Theorem (`32-M2b`):** unconditional pure-`ℚ` proof of `ExplicitPoleStripPositivityBundle`. -/
theorem explicit_pole_strip_positivity_bundle : ExplicitPoleStripPositivityBundle :=
  ⟨x_sq_bound, laplace_numerator,
    fun a x t ha hx => ⟨squared_gap a x t ha hx, squared_numerator a x t ha hx⟩,
    fun s w h j hj hjpos hw hh => positive_cone s w h j hj hjpos hw hh,
    hybrid_criterion, boundary_cubic, cubic_laplace_unit_scale_strip_nonnegative,
    cubic_laplace_pole_and_operator_prices.1,
    erh_guard_13_sqrt2_binary64_artifact_and_non_complete_monotonicity⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.ExplicitPoleLaplaceAndSquaredLaplaceStripPositivityBridge
